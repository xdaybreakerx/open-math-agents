#!/usr/bin/env bash
# tools/batch_census.sh lists check-proof runs in 15-minute slices after the first census (GitHub returns at most
# 1,000 runs per query), and puts heads check-proof accepted into rej.tsv next to the ones it rejected, so the batch
# shards skip both. The green runs themselves still reach the merger through its own queue, which this does not touch.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
now=$(date -u +%s); cursor=$(( now - 3600 ))
iso() { date -u -d "@$1" +%Y-%m-%dT%H:%M:%SZ; }
H1=$(printf 'a%.0s' {1..40}); H2=$(printf 'b%.0s' {1..40}); H3=$(printf 'c%.0s' {1..40}); H4=$(printf 'd%.0s' {1..40})
# the previous census: its cursor, nothing answered yet
mkdir -p "$T/prev"; iso "$cursor" > "$T/prev/cursor"; : > "$T/prev/done.tsv"; : > "$T/prev/rej.tsv"; : > "$T/prev/verdicts.jsonl"
(cd "$T/prev" && python3 -c 'import zipfile; z=zipfile.ZipFile("prev.zip","w"); [z.write(f) for f in ("cursor","done.tsv","rej.tsv","verdicts.jsonl")]')
# check-proof runs: a rejection 5 h before the cursor, an acceptance 30 min before it, an acceptance after it,
# and an acceptance 3 h before the cursor (older than the one-hour look-back for green runs: not listed again)
cat > "$T/runs.json" <<EOF
[{"display_title":"check-proof #11","head_sha":"$H1","created_at":"$(iso $((cursor - 18000)))","conclusion":"failure"},
 {"display_title":"check-proof #12","head_sha":"$H2","created_at":"$(iso $((cursor - 1800)))","conclusion":"success"},
 {"display_title":"check-proof #13","head_sha":"$H3","created_at":"$(iso $((cursor + 600)))","conclusion":"success"},
 {"display_title":"check-proof #14","head_sha":"$H4","created_at":"$(iso $((cursor - 10800)))","conclusion":"success"}]
EOF
cat > "$T/gh" <<'EOF'
#!/usr/bin/env bash
[[ $1 == api ]] || exit 9; shift
url="" jq="."
while (( $# )); do case $1 in --paginate) ;; -H) shift ;; --jq) jq=$2; shift ;; *) url=$1 ;; esac; shift; done
echo "$url" >> "$FAKE/calls"
case $url in
  *actions/artifacts\?name=bcensus*) body='{"artifacts":[{"id":1,"expired":false,"workflow_run":{"id":7}}]}' ;;
  *actions/artifacts\?name=*) body='{"artifacts":[]}' ;;
  */actions/runs/7) body='{"id":7,"path":".github/workflows/batch-check.yml","head_branch":"main","event":"schedule","repository":{"full_name":"o/r"},"head_repository":{"full_name":"o/r"}}' ;;
  */actions/artifacts/1/zip) cat "$FAKE/prev/prev.zip"; exit 0 ;;
  *check-proof.yml/runs\?status=*)
    st=${url#*status=}; st=${st%%&*}; range=${url#*created=}; from=${range%..*}; to=${range#*..}
    body=$(jq -c --arg s "$st" --arg f "$from" --arg t "$to" '{workflow_runs: [.[] | select(.conclusion == $s and .created_at >= $f and .created_at <= $t)]}' "$FAKE/runs.json") ;;
  search/issues*) body='{"items":[]}' ;;
  *) exit 1 ;;
esac
jq -r "$jq" <<< "$body"
EOF
chmod +x "$T/gh"; mkdir -p "$T/bin"; ln -s "$T/gh" "$T/bin/gh"
PATH="$T/bin:$PATH" FAKE=$T GH_TOKEN=x REPO=o/r OUT="$T/out" MAX_SHARDS=2 GITHUB_SERVER_URL="$T/nowhere" \
  bash "$repo/tools/batch_census.sh" > "$T/log" 2>&1 || { cat "$T/log"; exit 1; }
rej="$T/out/rej.tsv"
grep -q "^11	$H1	" "$rej"                       # the rejection, as before
grep -q "^12	$H2	" "$rej" && grep -q "^13	$H3	" "$rej"   # the acceptances: skipped by the shards
! grep -q "^14	" "$rej"                           # older than the look-back for green runs
# 15-minute slices: the failure listing starts 6 h before the cursor, the success listing 1 h before it
grep 'status=failure' "$T/calls" | head -n 1 | grep -q "created=$(iso $((cursor - 21600)))..$(iso $((cursor - 21600 + 900)))"
grep 'status=success' "$T/calls" | head -n 1 | grep -q "created=$(iso $((cursor - 3600)))..$(iso $((cursor - 2700)))"
[[ $(grep -c 'status=failure' "$T/calls") -ge 28 && $(grep -c 'status=success' "$T/calls") -ge 8 ]]
[[ $(cat "$T/out/cursor") == "$(iso $((cursor + 600)))" ]]
# the first census (no previous one) keeps 6-hour slices and lists no green runs
rm -rf "$T/out"; : > "$T/calls"; sed -i 's/name=bcensus/name=none/' "$T/gh"
PATH="$T/bin:$PATH" FAKE=$T GH_TOKEN=x REPO=o/r OUT="$T/out" MAX_SHARDS=2 GITHUB_SERVER_URL="$T/nowhere" \
  bash "$repo/tools/batch_census.sh" > "$T/log" 2>&1 || { cat "$T/log"; exit 1; }
! grep -q 'status=success' "$T/calls"
grep 'status=failure' "$T/calls" | head -n 1 | grep -q "created=2026-11-24T18:00:00Z..2026-11-25T00:00:00Z"
echo "batch census: 15-minute slices, green heads skipped, first census unchanged passed."
