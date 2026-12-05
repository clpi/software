# Contextual replacement, discovered and checked

Can `new` replace `old` inside any program it might run beside? The
contexts are infinite: every partner program of any size, every set of
starting configurations, every scheduler choice, every observer. Checking
them one at a time never finishes. Here the answer is *forced* by a small
certificate, and the certificate is found from the two programs alone,
checked by Lean, and refuted with a found context when it fails.

The model is [software-is-composable](https://github.com/clpi/software-is-composable)
at the PR #9 pin: commit `2961b7f7c1065328ca5268d7f894c05f179c3faf`, tree
`fc33bc8e64db4b365a504658970d1da5a2ef47b1`, Lean 4.19.0
(`lakefile.toml`). Boolean shared memory, two actors, one enabled
instruction per step; instructions halt, jump, branch, write and
atomicTestWrite.

## 1. The PR #9 result, reproduced at the pin

`Composition/Repro.lean` checks each claim of the scratch harness reported
for PR #9 against the pinned model (that harness itself is not in any
repository here, so this is a rebuild, not a rerun):

| Theorem | What it shows |
|---|---|
| `local_simulation`, `contextual` | The atomic acquire is simulated by the branch then write it replaces, and so refines it with every partner program, every set of roots and every scheduler choice |
| `isolated_forward`, `isolated_backward` | With the partner disabled, the two refine each other by observation in both directions: isolated testing cannot tell them apart |
| `mixed_collision` | With an atomic partner, the non-atomic version reaches a collision by a checked trace |
| `replaced_safe` (pinned), `reverse_rejected` | After replacement the collision is never reached, so non-atomic does not refine atomic |

## 2. Discovery (`discover.py`)

The certificate is a local simulation, one program counter at a time:
every step `new` takes from (pc, memory) is matched by a path `old` takes
from the same state to the same endpoint. The pinned `reach_refinement`
lifts it to every context. Per pc the engine tries, in order:

1. **Forcing rules** through `../saturation/exact/forcing.py`, the
   contract of idol-lib `metamath/contract.md` (PR 48): a schema over the
   instruction pair; its certificate is a scan for the positions that pin
   every hole; extraction reads them; every other premise (the old
   program's instruction at a pinned pc) is checked in that instance's
   own context; an unforced or ambiguous use is UNKNOWN, never a cached
   verdict. Each rule is a lemma proved once for every width, guard and
   target (`Composition/Rules.lean`).
2. **The old program's own run** from each of the 2^v memories. The local
   machine is deterministic, so this decides the pc; `checkPc_sound` is
   proved once and the kernel runs the check.
3. **A refutation**: a partner from a fixed family (the two programs
   themselves, and per bit a set, a clear and a flip) under which `new`
   reaches a configuration, or with an observer an observation, that
   `old` never does. The trace and the old network's reachable set,
   checked closed under steps, are both kernel-checked. Otherwise UNKNOWN.

For PR #9 the engine certifies atomic over non-atomic by `fuse`, `halt`,
`same`, and refutes the reverse with the atomic program as partner and the
collision trace `(0,0,0) (1,0,0) (1,2,1) (2,2,1)`, both checked by Lean.

## 3. Rules learned from scratch (`learn.py`)

Starting with no rules, the learning half of the workload is certified by
runs alone. For each pc the run every memory shares in each case of the
new instruction is its path shape; shapes are grouped and anti-unified
(positions equal in every instance share a hole), and each becomes a Lean
lemma stated for every memory width and program size, with a proof built
from the path's own constructors. Lean decides: of 25 candidates from 24
shapes, 12 prove and are kept (`results/Learned.lean`); the rest are
dropped, never used. Among the 12: the fusion rule of PR #9
(`atomicTestWrite` over `branch; write`, 65 instances), jump threading,
the constant branch, and identity per instruction kind.

**PR #9 is certified by learned rules only**, rules learned from other,
randomly generated programs: `learned_3` (fusion) at pc 0, `learned_4`
(halt) at pc 1, `learned_0` (write) at pc 2. Lean checks the certificate.

## 4. Measured (`results/discover.json`, `python3 gate.py results`)

Workload: 400 generated program pairs (1 to 3 memory bits, 3 to 8 pcs),
each `new` made from `old` by fusing, threading, constant-branch
contraction, and in about a third of pairs a mutation. Pairs are split by a
hash of their name; rules are learned on one half and used on the sealed
other half.

| Half | Pairs | Refine | Refuted | UNKNOWN | pcs | by hand rules | by learned rules | Disagreements | Certified but contradicted in a partner context |
|---|---|---|---|---|---|---|---|---|---|
| learning | 199 | 150 | 26 | 23 | | | | 0 | 0 |
| sealed | 201 | 141 | 27 | 33 | 1,112 | 1,049 | 1,048 | 0 | 0 |

Every sealed certificate (hand rules and learned rules separately) and
every refutation is checked by Lean (`check.sh`, `CHECK.log`): 0 failures,
no `sorry`.

**Cold against reuse, as memory widens** (PR #9's acquire with v - 1 extra
bits, one pc each):

| Memory bits | pcs | Memories | Discovery, runs | Discovery, rules | Lean, rule certificate | Lean, kernel runs every memory |
|---|---|---|---|---|---|---|
| 1 | 3 | 2 | 0.01 ms | 0.02 ms | 0.57 s | 0.61 s |
| 4 | 6 | 16 | 0.1 ms | 0.06 ms | 0.61 s | 0.87 s |
| 8 | 10 | 256 | 2.2 ms | 0.2 ms | 0.65 s | 9.4 s |
| 10 | 12 | 1,024 | 11 ms | 0.09 ms | 0.68 s | timed out (default heartbeats) |
| 16 | 18 | 65,536 | 1,138 ms | 0.13 ms | 0.87 s | not run |

The rule certificate's cost does not grow with the memory; enumeration
grows with it, and a search over contexts would grow with both the
memory and the number of contexts, without ever covering them all.

**Append and retract** (`replay`): 600 entries over 40 sealed pairs, each
appending a new instruction at one pc or retracting the latest edit there.
After each entry only certificates whose reads include the edited pc are
re-derived: 832 pc certificates instead of 3,463, with verdicts equal to a
cold rederivation after every entry.

## Not established

- The partner family is fixed and small; UNKNOWN (33 sealed pairs) means
  no local certificate and no refutation in that family, not that
  neither exists. Local simulation is sufficient for refinement, not
  necessary.
- Workload timings at 1 to 3 bits are microseconds and too close to call;
  the width table is where cost differs.
- A report pasted from work elsewhere (an Idol source-to-certificate path
  with 5,281 matched comparisons and reuse cutting old-state expansions
  from 32,259 to 5,293) could not be checked: its code and receipts are
  not in any repository or folder reachable here.
