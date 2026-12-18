#!/bin/sh
# CLEAR: the store's certificates, the proof-route selections, the
# exact normal form, the proofs of the store's rules, and the store's
# rewriting and rule learning, natively in Idol, by the compiler Idol builds from its own seed (no Zig,
# no Python in the compiler). The Python checkers run beside it and the
# gate requires the two to agree; the Lean code is untouched.
#
#   IDOL_BIN=/path/to/idol sh clear/run.sh
#
# IDOL_BIN is the compiler from `sh gate/driverrelease.sh --kit DIR` in a
# clpi/idol checkout (DIR/idol). Needs results/store, results/routes and
# results/clear/comps.json and learn_steps.json.
set -eu
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE/.."
IDOL_BIN="${IDOL_BIN:?set IDOL_BIN to the idol built by gate/driverrelease.sh --kit}"
mkdir -p results/clear
{
  echo "idol_sha256 $(sha256sum "$IDOL_BIN" | cut -d' ' -f1)"
  echo "idol_commit ${IDOL_COMMIT:-unrecorded}"
} > results/clear/compiler.txt
cat results/store/store.json results/store/store_sealed.json | "$IDOL_BIN" run clear/replay.id > results/clear/replay.txt
python3 clear/controls.py "$IDOL_BIN" results results/clear/controls.json > /dev/null
python3 clear/routes_check.py "$IDOL_BIN" results/routes/routes.json \
  results/route_store/lean-routes-idol-theorems-890397d.jsonl.gz results/clear/routes_check.json > /dev/null
python3 clear/nf_check.py "$IDOL_BIN" results results/clear/nf_check.json > /dev/null
python3 clear/nf_fuzz.py "$IDOL_BIN" results/clear/nf_fuzz.json > /dev/null
# the rule prover: nf.id's library part (everything above its main) and
# prove_main.id, joined into one program, since the self-hosted driver
# has no imports yet
PROVE_ID="$(mktemp --suffix=.id)"
sed '/^# --* main$/,$d' clear/nf.id > "$PROVE_ID"
cat clear/prove_main.id >> "$PROVE_ID"
python3 clear/prove_check.py "$IDOL_BIN" "$PROVE_ID" results/store/store.json results/clear/prove_check.json > /dev/null
# the store's search: rewriting under every strategy (store_main.id) and
# rule learning (learn_main.id, its tries decided by the prover above),
# each joined after replay.id's library part and ranges.id. Their input,
# results/clear/comps.json and learn_steps.json, is the front ends' output
# (clear/comps_export.py).
STORE_ID="$(mktemp --suffix=.id)"
LEARN_ID="$(mktemp --suffix=.id)"
sed '/^# --* main$/,$d' clear/replay.id > "$STORE_ID"
cp "$STORE_ID" "$LEARN_ID"
cat clear/ranges.id clear/store_main.id >> "$STORE_ID"
cat clear/ranges.id clear/learn_main.id >> "$LEARN_ID"
python3 clear/store_check.py "$IDOL_BIN" "$STORE_ID" results results/clear/store_check.json > /dev/null
python3 clear/learn_check.py "$IDOL_BIN" "$LEARN_ID" "$PROVE_ID" results results/clear/learn_check.json > /dev/null
rm -f "$PROVE_ID" "$STORE_ID" "$LEARN_ID"
tail -1 results/clear/replay.txt
