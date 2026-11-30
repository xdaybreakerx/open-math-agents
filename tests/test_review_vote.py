import datetime as dt
import importlib.util
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

os.environ.setdefault("REPO", "o/r")
TOOLS = Path(__file__).resolve().parents[1] / "tools"
sys.path.insert(0, str(TOOLS))
spec = importlib.util.spec_from_file_location("review_vote", TOOLS / "review_vote.py")
rv = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rv)

NOW = rv.pv.NOW


def iso(t):
    return t.strftime("%Y-%m-%dT%H:%M:%SZ")


def issue(n, *, labeled=True, title=None, updated=None, created=None, pr=False):
    i = {"number": n, "title": title or f"Review: p-{n}", "labels": [{"name": rv.LABEL}] if labeled else [],
         "updated_at": iso(updated or NOW - dt.timedelta(hours=1)),
         "created_at": iso(created or NOW - dt.timedelta(days=3)), "user": {"login": "rep"}, "body": ""}
    if pr:
        i["pull_request"] = {}
    return i


class FakeApi:
    """Answers the two listing calls; records every other call."""

    def __init__(self, fresh, labeled):
        self.fresh, self.labeled, self.calls = fresh, labeled, []

    def __call__(self, path, method="GET", fields=None, paginate=False):
        self.calls.append((method, path, paginate))
        if path.startswith("search/issues"):
            return {"items": self.fresh}
        if path.startswith(f"repos/{rv.REPO}/issues?"):
            return self.labeled
        return None


class Base(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.state = os.path.join(self.tmp.name, "state.json")
        patches = [mock.patch.object(rv, "STATE_PATH", self.state), mock.patch.object(rv, "DRY", False),
                   mock.patch.object(rv, "WRITE_GAP", 0), mock.patch.object(rv.time, "sleep"),
                   mock.patch.object(rv.proposal_check, "known_catalogue", return_value=(set(), None)),
                   mock.patch.object(rv, "maintainer_reviewed", return_value={})]
        for p in patches:
            p.start()
            self.addCleanup(p.stop)
        rv._writes.update(n=0, last=0.0)

    def tearDown(self):
        self.tmp.cleanup()

    def run_main(self, fresh, labeled, process=None):
        fake = FakeApi(fresh, labeled)
        seen = []

        def proc(it, ids, reviewed):
            seen.append(it["number"])
            return process(it) if process else None
        with mock.patch.object(rv, "api", fake), mock.patch.object(rv, "process", proc):
            rv.main()
        return seen, fake

    def saved(self):
        return json.loads(Path(self.state).read_text())

    def put(self, st):
        Path(self.state).write_text(json.dumps(st))


class ListReports(Base):
    def test_labeled_set_comes_from_the_uncapped_issues_list(self):
        labeled = [issue(n) for n in range(1, 1301)] + [issue(5000, pr=True), issue(5001, title="Bug: x")]
        fake = FakeApi([issue(9000, labeled=False)], labeled)
        with mock.patch.object(rv, "api", fake):
            fresh, lab = rv.list_reports()
        self.assertEqual([i["number"] for i in fresh], [9000])
        self.assertEqual(len(lab), 1300)  # past the 1,000 search cap; pull requests and other titles dropped
        lists = [c for c in fake.calls if c[1].startswith(f"repos/{rv.REPO}/issues?")]
        self.assertEqual(len(lists), 1)
        self.assertTrue(lists[0][2], "the issues list must be paginated")
        self.assertIn("labels=review-report", lists[0][1])
        searches = [c for c in fake.calls if c[1].startswith("search/")]
        self.assertTrue(all("-label" in urllib_unquote(c[1]) for c in searches), "search only for never-tallied reports")

    def test_search_error_is_retried_not_dropped(self):
        calls = {"n": 0}

        def flaky(path, method="GET", fields=None, paginate=False):
            if path.startswith("search/"):
                calls["n"] += 1
                if calls["n"] == 1:
                    raise RuntimeError("403 secondary rate limit")
                return {"items": [issue(7, labeled=False)]}
            return []
        with mock.patch.object(rv, "api", flaky), mock.patch.object(rv.time, "sleep"):
            fresh, _ = rv.list_reports()
        self.assertEqual([i["number"] for i in fresh], [7])


def urllib_unquote(s):
    import urllib.parse
    return urllib.parse.unquote(s)


class SkipUnchanged(Base):
    def test_unchanged_reports_are_skipped_on_the_next_pass(self):
        reports = [issue(1), issue(2), issue(3)]
        seen, _ = self.run_main([], reports)
        self.assertEqual(sorted(seen), [1, 2, 3])
        reports[1] = issue(2, updated=NOW - dt.timedelta(minutes=5))  # a new vote
        seen, _ = self.run_main([], reports)
        self.assertEqual(seen, [2])

    def test_report_is_read_again_when_its_24h_window_opens(self):
        created = NOW - dt.timedelta(hours=23)
        r = issue(1, created=created, updated=created)
        self.run_main([], [r])
        st = self.saved()
        self.assertIn("1", st)
        # same report, next pass after the window opened
        st["1"]["t"] = iso(created + dt.timedelta(hours=23, minutes=30))
        self.put(st)
        with mock.patch.object(rv.pv, "NOW", created + dt.timedelta(hours=24, minutes=1)):
            seen, _ = self.run_main([], [r])
        self.assertEqual(seen, [1])

    def test_revisit_after_revisit_hours(self):
        r = issue(1)
        self.run_main([], [r])
        st = self.saved()
        st["1"]["t"] = iso(NOW - dt.timedelta(hours=rv.REVISIT_HOURS + 1))
        self.put(st)
        seen, _ = self.run_main([], [r])
        self.assertEqual(seen, [1])

    def test_retry_and_errors_are_not_remembered(self):
        def p(it):
            if it["number"] == 1:
                return "retry"
            if it["number"] == 2:
                raise RuntimeError("boom")
        self.run_main([], [issue(1), issue(2), issue(3)], p)
        self.assertEqual(set(self.saved()), {"3"})

    def test_closed_reports_leave_the_state(self):
        self.run_main([], [issue(1), issue(2)])
        self.run_main([], [issue(2)])
        self.assertEqual(set(self.saved()), {"2"})

    def test_never_tallied_first_then_least_recently_processed(self):
        st = {"1": {"u": "x", "t": iso(NOW - dt.timedelta(hours=1))}, "2": {"u": "x", "t": iso(NOW - dt.timedelta(hours=3))}}
        self.put(st)
        seen, _ = self.run_main([issue(9, labeled=False)], [issue(1), issue(2), issue(3)])
        self.assertEqual(seen, [9, 3, 2, 1])

    def test_no_state_file_processes_everything(self):
        with mock.patch.object(rv, "STATE_PATH", ""):
            seen, _ = self.run_main([], [issue(1), issue(2)])
            seen2, _ = self.run_main([], [issue(1), issue(2)])
        self.assertEqual((sorted(seen), sorted(seen2)), ([1, 2], [1, 2]))


class Throttle(Base):
    def test_writes_are_capped_per_pass(self):
        written = []

        def p(it):
            rv.write(f"repos/o/r/issues/{it['number']}/comments", "POST", {"body": "t"})
            written.append(it["number"])
        with mock.patch.object(rv, "MAX_WRITES", 2):
            seen, fake = self.run_main([], [issue(1), issue(2), issue(3), issue(4)], p)
        self.assertEqual(written, [1, 2])
        self.assertEqual(seen, [1, 2, 3])  # the third hit the cap and stopped the pass
        self.assertEqual(set(self.saved()), {"1", "2"})  # 3 and 4 are taken first next time
        self.assertEqual(len([c for c in fake.calls if c[0] == "POST"]), 2)

    def test_writes_are_spaced(self):
        sleeps = []
        with mock.patch.object(rv, "WRITE_GAP", 1.0), mock.patch.object(rv.time, "sleep", sleeps.append), \
                mock.patch.object(rv, "api", lambda *a, **k: None):
            rv.write("a", "POST", {})
            rv.write("b", "POST", {})
        self.assertEqual(len(sleeps), 1)
        self.assertGreater(sleeps[0], 0.5)

    def test_tally_comment_goes_through_the_throttle(self):
        with mock.patch.object(rv, "api", return_value=[]) as api, mock.patch.object(rv, "MAX_WRITES", 0):
            with self.assertRaises(rv.WriteBudget):
                rv.comment(5, "body")
        self.assertFalse([c for c in api.call_args_list if c.args[1:2] == ("POST",)])


if __name__ == "__main__":
    unittest.main()
