#!/bin/sh
# Finest-grain comparison: every 64-bit input, every callee. Needs the
# results of ../run.sh, python3 with z3-solver, and cargo (egg 0.9.5).
set -eu
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE/.."
# one run at a time per results directory: overlapping runs would read and
# overwrite each other's outputs
mkdir -p results
exec 9> results/.run.lock
flock -n 9 || { echo "another run_exact.sh holds results/.run.lock" >&2; exit 1; }
IDOL_LIB="${IDOL_LIB:?set IDOL_LIB to a clpi/idol-lib checkout}"
W=wsat/target/release/wsat
(cd egg-floor && cargo build --release -q)
E=egg-floor/target/release/egg-floor
mkdir -p results/exact
python3 harvest.py "$IDOL_LIB" results/cross.tsv --cross
python3 bench.py $W results/cross.tsv results/cross.json \
  "decide=--engine decide" "witness=" "greedy=--engine greedy" "saturate=--engine saturate" \
  "saturate_beh=--engine saturate --with-beh" \
  "sat_bound=--engine saturate --alloc 100000 --match 2000000 --rounds 60"
gzip -f results/cross.json
for c in real suites cross; do
  python3 exact/xdecide.py $W results/$c.tsv > results/exact/${c}_xdecide.jsonl
  python3 exact/z3only.py results/$c.tsv > results/exact/${c}_z3.jsonl
  t0=$(python3 -c 'import time;print(time.perf_counter())')
  $E 10000 2 < results/$c.tsv > results/exact/${c}_egg.jsonl
  python3 -c "import time,json;print(json.dumps({'wall_s':round(time.perf_counter()-$t0,4)}))" > results/exact/${c}_egg.wall
done
# every equality among every term of the library, in one pass
mkdir -p results/allpairs
for m in full nonf pairwise; do
  python3 exact/allpairs.py "$IDOL_LIB" $m results/allpairs/$m > /dev/null
done
python3 -c "import sys,os,json;sys.path[:0]=['exact','.'];from allpairs import collect;o=collect(sys.argv[1]);open('results/allpairs/terms.txt','w').write('\\n'.join(sorted(o))+'\\n')" "$IDOL_LIB"
$E classes 10000 10 30 < results/allpairs/terms.txt > results/allpairs/egg_10k.json
$E classes 100000 60 30 < results/allpairs/terms.txt > results/allpairs/egg_100k.json
$E classes 2000000 300 1000 < results/allpairs/terms.txt > results/allpairs/egg_2m.json
# differential soundness of the normal form against the solver
python3 exact/fuzz_nf.py 20000 1 results/allpairs/fuzz_1.json
python3 exact/fuzz_nf.py 20000 2 results/allpairs/fuzz_2.json
# the same pass across languages: every Python function in PY_ROOTS joins
# the Idol terms under the 64-bit observer
PY_ROOTS="${PY_ROOTS:-$IDOL_LIB}"
C_ROOTS="${C_ROOTS:-$IDOL_LIB}"
python3 exact/allpairs.py "$IDOL_LIB" full results/allpairs/x_full $PY_ROOTS > /dev/null
for s in 1 2 3; do python3 exact/fuzz_mod.py 40000 $s results/allpairs/fuzzmod_$s.json > /dev/null; done
# arrival: replay idol-lib's history through the append-only index, one
# commit in forty plus HEAD, then the Python roots; the classes it ends
# with must be the classes of the one pass over HEAD
mkdir -p results/index
rm -f results/index/idol.jsonl results/index/arrivals.jsonl
ARR="$(mktemp -d)"
for c in $(git -C "$IDOL_LIB" log --reverse --format=%h | awk 'NR%40==1') $(git -C "$IDOL_LIB" rev-parse --short HEAD); do
  git -C "$IDOL_LIB" worktree add -f --detach "$ARR/$c" "$c" > /dev/null 2>&1
  python3 exact/index.py add results/index/idol.jsonl "$c" "$ARR/$c" >> results/index/arrivals.jsonl
  LAST="$c"
done
python3 exact/index.py add results/index/idol.jsonl "python-$LAST" "$ARR/$LAST" $PY_ROOTS >> results/index/arrivals.jsonl
python3 exact/index.py check results/index/idol.jsonl > results/index/check.json
python3 exact/index.py classes results/index/idol.jsonl results/index/idol.classes.json > /dev/null
for c in $(ls "$ARR"); do git -C "$IDOL_LIB" worktree remove --force "$ARR/$c"; done
# whole loops and functions across Idol, C and Python, matched by
# behaviour; then rewrite each proven class to its cheapest member
python3 exact/test_review.py   # the review's four counterexamples stay fixed
python3 exact/test_exact_findings.py  # sealed fires, signals, content-based caches
python3 exact/controls.py   # displaced routes kept, full bodies, wrapping sums
mkdir -p results/loops
python3 exact/loops.py results/loops/loops.json "$IDOL_LIB" $C_ROOTS -- $PY_ROOTS > /dev/null
python3 exact/extract.py "$IDOL_LIB" results/allpairs/x_full.classes.json results/loops/loops.json results/rewrite.json $PY_ROOTS > /dev/null
mkdir -p results/synth
python3 exact/synth.py results/synth/synth.json "$IDOL_LIB" $C_ROOTS -- > /dev/null
# the same rewrites compiled by gcc and clang at -O2 (needs both)
mkdir -p results/cc
python3 exact/cmp_cc.py results/synth/synth.json results/cc/cc.json "$IDOL_LIB" $C_ROOTS > /dev/null
# rules learned on one half of the components (by a hash of the site)
# rewrite the sealed other half by direct use of proved forcing rules;
# timed against enumeration alone and rules then enumeration, then compiled
mkdir -p results/rules
rm -f results/rules/cc_rules.json   # never gate an older run's compiler report
RULES_ENUM=1 python3 exact/rules.py results/synth/synth.json results/rules/rules.json "$IDOL_LIB" $C_ROOTS > results/rules/run.log
python3 -c "import json,sys;d=json.load(open(sys.argv[1]));json.dump({'rewrites':[{'site':r['site'],'before':r['before'],'after':r['after']} for r in d['sealed_rewrites']]},open(sys.argv[2],'w'))" results/rules/rules.json results/rules/as_synth.json
python3 exact/cmp_cc.py results/rules/as_synth.json results/rules/cc_rules.json "$IDOL_LIB" $C_ROOTS > /dev/null
rm results/rules/as_synth.json
# one store: grown from its own proved results to a fixpoint, then the
# sealed half rewritten by replayed derivations and compiled
# rules nobody wrote that gcc and clang both miss: enumerated, proved at
# 64 bits, compiled by both at -O2 and scored by llvm-mca (needs both)
mkdir -p results/discover
python3 exact/discover.py results/discover/discover.json 3 > results/discover/run.log
mkdir -p results/store
rm -f results/store/cc_store.json
python3 exact/store.py results/synth/synth.json results/store "$IDOL_LIB" $C_ROOTS --discovered results/discover/discover.json -- results/loops/loops_undecided.jsonl > results/store/run.log
python3 exact/cmp_cc.py results/store/store_sealed.json results/store/cc_store.json "$IDOL_LIB" $C_ROOTS > /dev/null
# every proof route of every sealed equality, selectable under any
# weighting, and searched again retroactively when rules are appended
mkdir -p results/routes
python3 exact/routes.py results results/routes/routes.json > results/routes/run.log
# one append-only route store over these and the Lean theorems' routes
# (clpi/idol-theorems receipts/routes at 890397d, copied in, sha256 pinned)
mkdir -p results/route_store
python3 exact/route_store.py results/route_store/lean-routes-idol-theorems-890397d.jsonl.gz \
  results/routes/routes.json results/route_store/route_store.json > results/route_store/run.log
# proved rewrites of real corpus subterms that gcc and clang both miss, timed
mkdir -p results/corpus
python3 exact/corpus_cc.py results/corpus/corpus.json "$IDOL_LIB" $C_ROOTS > results/corpus/run.log
# the certificates and route selections checked again in Idol, natively
sh clear/run.sh > /dev/null
python3 exact/gate_exact.py results
