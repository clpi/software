# Example: Dirichlet's theorem in Mathlib

Root: `Nat.forall_exists_prime_gt_and_eq_mod` (infinitely many primes in every coprime residue class), Mathlib 56a00585, Lean 4.35.0. Editable: all of `Mathlib`.

- Graph: 67,438 constants reachable from the theorem.
- `rank`: 154 instance and simp detours reached from at most 4 Mathlib declarations, each bound at 20 or more.
- `trial`: 112 fail to compile, 42 compile. 11 shrink the closure, measured with the fixed trial dump (a first run without the fix overestimated several of them, for example `Subalgebra.normedRing` at −66 when it really adds 17).
- Together (`combine.py`: each changed Mathlib file compiled with all its detours against the built Mathlib, all splices merged): 67,438 -> 67,089, so 349 fewer constants, 397 removed and 48 added. The 11 add up with no interaction.
- `mathlib.patch`: 14 Mathlib files, 17 attribute lines, no statement changed. Largest single detours: `invariantBasisNumber_of_nontrivial_of_commRing` at `equivOfPiLEquivPi` (−108), `Polynomial.instIsCancelMulZeroOfIsCancelAdd` in polynomial unique factorization (−57), `Submodule.instIsReduced` in Dedekind-domain torsion (−42).

What is and is not checked: every changed file compiles against Mathlib's built files, and statements are unchanged, so every downstream file stays valid. A full rebuild of Mathlib with the patch was not run (it takes hours on the 4-core measuring machine). The closure count is exact for the reason in the main README.

Files: `cfg.json` (set `project` to any Lake project that depends on this Mathlib), `cands.tsv`, `results.jsonl`, `removed.txt`, `added.txt`, `combine.py`.
