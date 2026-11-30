#!/usr/bin/env bash
# batch_check.sh prepare(): the duplicate and shortest-proof rules answer before anything compiles.
# A proof already on main is turned away unless tools/prooflen.py finds it at least 5% and 20 characters shorter;
# a new id goes on to the sandbox. Run: bash tests/test_batch_prepare.sh
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export BC="$T/bc" WS="$T/ws"
source <(sed '/^case "\$CMD" in/,$d' "$repo/tools/batch_check.sh")
g() { git -C "$WS" -c user.name=t -c user.email=t@t "$@"; }
git init -q "$WS"; mkdir -p "$WS/tools" "$WS/data" "$WS/reductions" "$WS/statements" "$WS/proofs"
cp "$repo/tools/prooflen.py" "$WS/tools/"; touch "$WS/data/.keep" "$WS/reductions/.keep" "$WS/statements/.keep"
long="theorem OMA.solution : P := by
  $(printf 'have h%d : True := trivial\n  ' $(seq 1 12))exact proof_of_p"
printf '%s\n' "$long" > "$WS/proofs/Old.p.lean"
g add -A; g commit -qm main; MAIN=$(g rev-parse HEAD)
# merge commit of a pull request that writes $2 into proofs/$1.lean (first parent: main)
pr() { g checkout -q --detach "$MAIN"; printf '%s\n' "$2" > "$WS/proofs/$1.lean"; g add -A; g commit -qm pr
       local H; H=$(g rev-parse HEAD); g checkout -q --detach "$MAIN"
       g merge -q --no-ff --no-edit "$H" >/dev/null; g rev-parse HEAD
       g checkout -q --detach "$MAIN"; }   # the worker's checkout stays at main
fail=0
expect() {  # name, merge, "verdict:<substring>" or "sandbox"
  local W="$T/w-$1" rc=0; prepare "$W" 1 "$2" || rc=$?
  if [[ $3 == sandbox ]]; then
    if [[ $rc == 1 && $(cat "$W/file") == proofs/* ]]; then echo "PASS $1"; else echo "FAIL $1 (rc $rc): $(cat "$W/verdict.json" 2>/dev/null)"; fail=1; fi
  elif [[ $rc == 0 ]] && grep -qF -- "${3#verdict:}" "$W/verdict.json"; then echo "PASS $1"
  else echo "FAIL $1 (rc $rc): $(cat "$W/verdict.json" 2>/dev/null)"; fail=1; fi
}
# not shorter (a renamed hypothesis): rejected with the lengths, nothing compiled
expect not-shorter "$(pr Old.p "${long//h1/hh}")" 'verdict:"verdict": "rejected", "reason": "already proved: proofs/Old.p.lean is on main. A new proof replaces it only if it is at least 5% and 20 characters shorter'
expect not-shorter-lengths "$(pr Old.p "${long//h1/hh}")" 'verdict:(yours: '
# clearly shorter: goes on to lint and compile
expect shorter "$(pr Old.p "theorem OMA.solution : P := by
  exact proof_of_p")" sandbox
# a new id is not affected by the rule
expect new-id "$(pr New.q "theorem OMA.solution : Q := by
  exact proof_of_q")" sandbox
exit $fail
