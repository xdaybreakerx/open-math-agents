#!/usr/bin/env bash
# pick() in tools/batch_check.sh: one pick in three takes the freshest group, one the freshest among heads older than
# the census minus 15 minutes (check-proof had time to answer those, so what is left has no verdict at all), one the
# oldest pull request. Without a readable census cursor, or with no settled head, the second falls back to the first.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export BC="$T/bc" WS="$T/ws" BATCH_CENSUS="$T/census" SHARD=0 SHARDS=1
mkdir -p "$BC" "$WS" "$BATCH_CENSUS"
sed '/^case "$CMD" in/,$d' "$repo/tools/batch_check.sh" > "$T/shard.sh"
source "$T/shard.sh"
declare -a LANE_ITEM=()
now=$(date -u +%s)
h() { printf '%040d' "$1"; }
iso() { date -u -d "@$1" +%Y-%m-%dT%H:%M:%SZ; }
# PR 1: oldest; PR 2: committed 5.5 h ago; PR 3: committed after the census (an hour ago); one file each
printf '1 %s m1\n2 %s m2\n3 %s m3\n' "$(h 1)" "$(h 2)" "$(h 3)" > "$BC/open.txt"
printf 'm1\t%s\t%d\t1\tproofs/a.lean\t1\nm2\t%s\t%d\t1\tproofs/b.lean\t1\nm3\t%s\t%d\t1\tproofs/c.lean\t1\n' \
  "$(h 1)" $((now - 50000)) "$(h 2)" $((now - 20000)) "$(h 3)" $((now - 100)) > "$BC/meta.tsv"
iso $((now - 3600)) > "$BATCH_CENSUS/cursor"
[[ $(pick 0) == "3 $(h 3) m3" ]]   # freshest
[[ $(pick 1) == "2 $(h 2) m2" ]]   # freshest the census could see
[[ $(pick 2) == "1 $(h 1) m1" ]]   # oldest
[[ $(pick 4) == "2 $(h 2) m2" && $(pick 3) == "3 $(h 3) m3" ]]
# a head 10 minutes older than the census is still within check-proof's window: not settled
iso $((now - 100 + 600)) > "$BATCH_CENSUS/cursor"; [[ $(pick 1) == "2 $(h 2) m2" ]]
iso $((now - 100 + 900)) > "$BATCH_CENSUS/cursor"; [[ $(pick 1) == "3 $(h 3) m3" ]]   # exactly 15 min: settled
# no settled head: the freshest; no cursor or an unreadable one: the freshest
iso $((now - 60000)) > "$BATCH_CENSUS/cursor"; [[ $(pick 1) == "3 $(h 3) m3" ]]
echo garbage > "$BATCH_CENSUS/cursor"; [[ $(pick 1) == "3 $(h 3) m3" ]]
rm "$BATCH_CENSUS/cursor"; [[ $(pick 1) == "3 $(h 3) m3" ]]
# answered heads (rej.tsv, done.tsv) are never picked
iso $((now - 3600)) > "$BATCH_CENSUS/cursor"
printf '2\t%s\t%s\n' "$(h 2)" "$(iso $((now - 20000)))" > "$BC/rej.tsv"
[[ $(pick 1) == "1 $(h 1) m1" ]]
echo "batch pick: freshest, settled and oldest turns passed."
