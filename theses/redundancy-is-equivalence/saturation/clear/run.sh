#!/bin/sh
# CLEAR: the store's certificates, the proof-route selections, the
# exact normal form, the proofs of the store's rules, and the store's
# rewriting, rule learning, completion and residual search, natively in Idol, by the compiler Idol builds from its own seed (no Zig,
# no Python in the compiler). The Python checkers run beside it and the
# gate requires the two to agree; the Lean code is untouched.
#
#   IDOL_BIN=/path/to/idol IDOL_LIB=/path/to/idol-lib sh clear/run.sh
#
# IDOL_BIN is the compiler from `sh gate/driverrelease.sh --kit DIR` in a
# clpi/idol checkout (DIR/idol). Needs results/store, results/routes and
# results/clear/comps.json, learn_steps.json and synth_ref.txt, and
# IDOL_LIB, the idol-lib checkout at 8e2a093 the front end reads.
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
# each joined after replay.id's library part and ranges.id (store_main.id
# also after rewrite.id). Their input,
# results/clear/comps.json and learn_steps.json, is the front ends' output
# (clear/comps_export.py).
STORE_ID="$(mktemp --suffix=.id)"
LEARN_ID="$(mktemp --suffix=.id)"
COMPLETE_ID="$(mktemp --suffix=.id)"
sed '/^# --* main$/,$d' clear/replay.id > "$STORE_ID"
cp "$STORE_ID" "$LEARN_ID"
cp "$STORE_ID" "$COMPLETE_ID"
cat clear/ranges.id clear/rewrite.id clear/store_main.id >> "$STORE_ID"
cat clear/ranges.id clear/learn_main.id >> "$LEARN_ID"
cat clear/ranges.id clear/rewrite.id clear/complete_main.id >> "$COMPLETE_ID"
python3 clear/store_check.py "$IDOL_BIN" "$STORE_ID" results results/clear/store_check.json > /dev/null
python3 clear/learn_check.py "$IDOL_BIN" "$LEARN_ID" "$PROVE_ID" results results/clear/learn_check.json > /dev/null
# completion: critical overlaps of the store's rules, their probes (drawn
# with Python's own Mersenne Twister, reproduced in Idol), the diverging
# probes and their steps (complete_main.id), then rules learned from those
# steps by learn_main.id and the prover, and divergence measured again
python3 clear/complete_check.py "$IDOL_BIN" "$COMPLETE_ID" "$LEARN_ID" "$PROVE_ID" results results/clear/complete_check.json > /dev/null
# the residual search: exact/synth.py's enumeration (samples drawn with
# Python's generator, libraries built and looked up as synth.py does) on
# every subterm of every component, then each candidate proved by the
# rule prover above. Its reference, results/clear/synth_ref.txt, is
# synth.py's own plan, library and lookup (clear/synth_ref.py).
SYNTH_ID="$(mktemp --suffix=.id)"
sed '/^# --* main$/,$d' clear/replay.id > "$SYNTH_ID"
cat clear/ranges.id clear/synth_main.id >> "$SYNTH_ID"
python3 clear/synth_check.py "$IDOL_BIN" "$SYNTH_ID" "$PROVE_ID" results results/clear/synth_check.json > /dev/null
FRONT_ID="$(mktemp --suffix=.id)"
sed '/^# --* main$/,$d' clear/replay.id > "$FRONT_ID"
cat clear/idolfront_main.id >> "$FRONT_ID"
python3 clear/idolfront_check.py "$IDOL_BIN" "$FRONT_ID" "${IDOL_LIB:?set IDOL_LIB to the idol-lib checkout at 8e2a093}" results/clear/idolfront_check.json > /dev/null
# the front end's symbolic execution and table pass: idolunits_main.id
# joined after replay.id's library and idolfront_main.id's parser (cut
# at its driver)
UNITS_ID="$(mktemp --suffix=.id)"
sed '/^# --* main$/,$d' clear/replay.id > "$UNITS_ID"
sed '/^# --* driver$/,$d' clear/idolfront_main.id >> "$UNITS_ID"
cat clear/idolunits_main.id >> "$UNITS_ID"
python3 clear/idolunits_check.py "$IDOL_BIN" "$UNITS_ID" "$IDOL_LIB" results/clear/idolunits_check.json > /dev/null
# the C front end: preprocessor, parser, C lowering, collect_c, the C
# constant tables and read types (cfront_main.id after the units program
# cut at its driver), checked stage by stage against exact/units.py, and
# all of comps.json from source
CFRONT_ID="$(mktemp --suffix=.id)"
sed '/^# --* main$/,$d' clear/replay.id > "$CFRONT_ID"
sed '/^# --* driver$/,$d' clear/idolfront_main.id >> "$CFRONT_ID"
sed '/^# --* driver$/,$d' clear/idolunits_main.id >> "$CFRONT_ID"
cat clear/cfront_main.id >> "$CFRONT_ID"
python3 clear/cfront_check.py "$IDOL_BIN" "$CFRONT_ID" "$IDOL_LIB" results/clear/cfront_check.json > /dev/null
# the Python front end: tokenizer, parser (ast.dump exactly), units.pyir,
# collect_python on the executor (pyfront_main.id after the units program
# cut at its driver and at its fold, which pyfront_main.id replaces with
# one that also evaluates Python's integers), checked stage by stage
PYFRONT_ID="$(mktemp --suffix=.id)"
sed '/^# --* main$/,$d' clear/replay.id > "$PYFRONT_ID"
sed '/^# --* driver$/,$d' clear/idolfront_main.id >> "$PYFRONT_ID"
sed '/^# --* driver$/,$d' clear/idolunits_main.id | sed '/^# --* fold$/,/^# --* end fold$/d' >> "$PYFRONT_ID"
cat clear/pyfront_main.id >> "$PYFRONT_ID"
python3 clear/pyfront_check.py "$IDOL_BIN" "$PYFRONT_ID" "$IDOL_LIB" results/clear/pyfront_check.json > /dev/null
rm -f "$PROVE_ID" "$STORE_ID" "$LEARN_ID" "$COMPLETE_ID" "$SYNTH_ID" "$FRONT_ID" "$UNITS_ID" "$CFRONT_ID" "$PYFRONT_ID"
tail -1 results/clear/replay.txt
