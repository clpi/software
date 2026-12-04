# closure-engine

Shrinks the dependency closure of chosen theorems in any Lean 4 project, by changing proofs and never statements.

The closure of a theorem is every constant its proof reaches: definitions, lemmas, instances, down to the kernel. A smaller closure means the theorem needs less mathematics. This tool finds proofs that reach less, checks each one compiles, and measures each change exactly.

## Why it is exact

A declaration's dependency edges come from its own type and proof. Changing one proof never changes another declaration's edges, and a change that keeps the statement keeps every downstream declaration valid. So:

- a move is safe exactly when the changed declaration still compiles;
- its effect is the closure of the graph with that declaration's edges replaced, counted from the roots;
- after one build with many moves, the closure of any subset of them is the closure of the before-graph and after-graph merged, with each changed declaration taking its old or new edges. `select` uses this to choose the kept subset with no further compilation.

## Use

```
cat > cfg.json <<'J'
{"project": "/path/to/lake/project", "import": "Main",
 "roots": ["riemannHypothesis"], "editable": ["Lib", "New"]}
J
python3 closure.py graph   cfg.json --out graph.tsv          # one pass from the roots
python3 closure.py rank    cfg.json graph.tsv --out cands.tsv # instances and simp lemmas reached from few declarations
python3 closure.py trial   cfg.json graph.tsv cands.tsv --jobs 3   # compile each detour, splice, measure
python3 closure.py apply   cfg.json graph.tsv results.jsonl  # write winners into the tree
lake build                                                   # one build with every winner
python3 closure.py graph   cfg.json --out after.tsv
python3 closure.py select  cfg.json graph.tsv after.tsv results.jsonl --out keep.json
```

Then revert the declarations not in `keep.json` (or rerun `apply --only keep.json` on a clean tree), build, and `measure --before graph.tsv` to confirm.

`editable` names the module prefixes the tool may change. It can be your own library or a dependency such as `Mathlib`: a detour inside Mathlib is checked against Mathlib's built files, which is valid for the same reason (statements are unchanged).

## Moves

- Instance detour: `attribute [-instance] X in` before a declaration whose instance search reached `X`. Search then takes another route, often one already in the closure.
- Simp detour: `attribute [-simp] X in` the same way for a simp lemma.

Both are found by `rank`: for every instance and simp lemma in the closure, the declarations of the editable code that reach it through non-editable code only, and an upper bound on what cutting it could save (remove every editable edge into it and recount).

## Results

- GRH formalization (lsernau/grh-lean @ 72fead10, see `../grh-compact`): cut 33. 27 detours passed trial, one combined build, `select` kept 18 declarations and predicted 212,373 constants; the rebuild measured exactly 212,373 (from 212,690).
- Mathlib's Dirichlet theorem (`examples/dirichlet`): 67,438 -> 67,089 constants from 11 detours in 14 Mathlib files, each file compiled against built Mathlib.
- A bug the combined build exposed and this version fixes: a recompiled declaration can reach library constants that were outside the old closure, and the old graph has no edges for them. The trial dump now walks everything the recompiled file reaches, so such constants carry their whole subtree.
