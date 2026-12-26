# Witnessed saturation inside the bound

Everything here is stated inside the finite resolved bound: a finite
set of terms, a finite rule set, finite witness points, finite fuel.

## This round: the Python front end in Idol, so every front end is Idol

The last front end still in Python is now Idol too. Everything
`exact/units.py` does from a `.py` file to its components is in
`clear/pyfront_main.id` (about 3,500 lines, joined after
`clear/replay.id`'s library, `clear/idolfront_main.id`'s parser and
`clear/idolunits_main.id`'s executor), and `clear/pyfront_check.py`
compares each stage with CPython 3.13 and units.py on all 290 Python files
of idol-lib at 8e2a093:

- **Tokens**: CPython's tokenizer (indentation, brackets, line joins,
  numbers of every base with underscores, string prefixes, f-strings with
  nested fields and specs as one token). 230,606 tokens, identical.
- **Trees**: CPython's grammar by recursive descent, every statement and
  expression form, written out exactly as `ast.dump` does: constant reprs
  (string escapes with `str.isprintable`'s table for Unicode 15.1, bytes,
  big integers in decimal, floats as the shortest string that rounds back,
  subnormals and `inf` included, complex), f-strings as `JoinedStr` with
  conversions, specs and `=` debugging, adjacent literals merged. All 290
  modules identical character for character.
- **Running** (units.py's `pyir` and `collect_python`): the statement
  subset (`pyfront.expr` for terms, `range` loops, `for x in seq` with its
  run-wide counters, while loops, stores, effects), the module's pure
  top-level functions as helpers, every function in `ast.walk`'s order run
  on `idolunits_main.id`'s executor as language `py`, calls to the
  module's other functions named by the crc32 of `repr(ast.dump(f))`, and
  constant folding by `sem.evz` over unbounded integers (big integers in
  Idol: shifts, floor division and remainder, bitwise operators on
  negative values, the fixed values Python's division by zero and negative
  shifts get). All 1,031 functions run the same statements; all 182
  components identical, with the same loop ids and unit counts.
- **Fuzz**: 200 random modules per seed (every statement and expression
  form, f-strings, escapes, numbers, and functions in pyir's subset with
  constant loops that fold big values), all three stages. Seed 20261226:
  767 functions, 870 components; seed 7: 788 and 699; seed 99: 745 and
  718; every one identical.

The executor needed three small hooks, none of which raises
`idolunits_main.id`'s SPEC census: a helper's loop ids may start with
`py`, mk_ite treats Python's six comparisons like `ne`/`eq`/`lt`/`le`
(the pycmp texts are made consecutively, so one range test does it), and
its fold sits in a marked block that the Python program replaces with one
that also evaluates Python's integers. Python's `call`, `idx` and `ite`
run as the executor's own and are written out with their Python names.

One fix in units.py: `collect_all` now lifts CPython's recursion limit.
Under the default 1,000 frames, unrolling `cron/verify.py`'s `day` (24
hours of 60 minutes) raised RecursionError part way, at a depth that
depended on how deep the caller's stack already was, so the same sources
gave different units from different callers. No current result reads
Python units, and the Idol and C results are unchanged by it (see the
rerun below).

Two review findings on the C front end's `#if` (from PR 25) are fixed:
character constants are evaluated (`'a'`, escapes, `'\xff'` as -1,
multi-character constants as gcc packs them) instead of counting as 0,
and values carry gcc's signedness (a `u` suffix or a constant past
INT64_MAX is unsigned, the usual conversions spread it, comparisons,
division and right shifts follow it), so `#if -1 < 1U` is false as in
gcc. The C fuzz now writes `#if` and `#elif` conditions over these;
against the merged evaluator only 134 of 200 files came out identical,
now all 200 do on each seed (seed 20261225: 65,377 tokens, 866
functions, 788 components; seed 7: 70,307, 879 and 890; seed 99: 72,835,
912 and 889), and the corpus is unchanged.

Two review findings on that work (from PR 26) are fixed. A debug
f-string's text (`f"{café=}"`) is read as code points, not bytes, so
non-ASCII text in it comes out as CPython has it. And identifiers are
kept as CPython keeps them, in NFKC form: `def f(K): return K + 1` with a
Kelvin sign is one name `K`, a fullwidth `ｘ` is `x`, a ligature `ﬁx` is
`fix`, combining marks are put in canonical order and composed, Hangul
jamo compose. The program carries Unicode 15.1's tables for this
(decompositions of the 4,516 identifier code points that have one,
combining classes, the 1,340 primary composites), which the check
regenerates from CPython's own unicodedata and requires equal, along with
the printable table. The fuzz now writes such names and debug
f-strings, and writes some functions with a parameter spelled one way
and used another (`x` as `ｘ`), so the run stage sees them too. On seed 7
(157 of 200 files carry such a name or f-string) the merged program gets
38 of 200 trees and 37 of 785 components right; now all 200 and 785 are,
and seeds 20261226 and 99 are all identical too (760 functions and 781
components; 740 and 794). The corpus is unchanged: 290 tokens files, 290
trees, 1,031 functions, 182 components. Placing the tables also showed a
bug in the pinned compiler: a long global string literal corrupts other
string literals and text reads in a large program, so the tables, the
printable one included, are literals inside the functions that read
them.

`clear/pyfront_main.id` meets the SPEC census as a new file must (zero
indent, tab, name, gap and `@`); like the other 13 CLEAR files it still
uses control words, brackets and call parentheses, which the census
leaves open until the native compiler admits SPEC's forms.

Every CLEAR check is rerun (`clear/run.sh`, idol `6c5e9fbf`, 27 min):
every result unchanged but for timings, comps.json byte for byte the
same, and `exact/gate_exact.py` is ALL PASS with 91 gates (one new: the
Python front end).

Not in Idol: the compiler baseline and z3's runs, which stay outside
oracles the checks compare against.

## Earlier: the C front end in Idol, and all of comps.json from source

The components CLEAR reads now come from Idol for C code too. Every step
`exact/units.py` takes from a `.c` file to its components with their
variable domains is in Idol (`clear/cfront_main.id`, about 4,400 lines,
joined after `clear/replay.id`'s library, `clear/idolfront_main.id`'s
parser and `clear/idolunits_main.id`'s executor), and
`clear/cfront_check.py` compares each stage with Python on all 184 C files
of idol-lib at 8e2a093:

- **Preprocessing**: what `units.preprocess` gets from `gcc -E -P`
  (Python's universal newlines, `#include` lines dropped, units.py's
  typedef prefix and `-D` flags, line splices and comments, object- and
  function-like macros expanded by the C standard's rules with hide sets,
  `#if` arithmetic with `defined`). 192,956 tokens, identical token for
  token.
- **Parsing**: pycparser's recursive descent (the version installed,
  3.x), mirrored rule for rule, with `units.parse_c`'s retry loop: a type
  name the left-out headers would declare stops the parse, and it is
  declared as a 64-bit integer type (unsigned when its name says so) and
  the parse tried again, as Python picks the name (the word before the
  error token, the token itself, or for an error with no position every
  unknown name in a parameter list). 14 files need it. All 4,547
  top-level trees identical.
- **Lowering** (units.py's `CF`): C's integer types, integer promotion
  and the usual conversions, masks for the narrow types, unsigned
  comparisons and shifts as their own operations, signed division and
  remainder as calls, constants typed by suffix and value up to
  2^64 - 1. All 1,028 functions lower to the same statements, character
  for character.
- **Running and the tables**: collect_c's order (declarations first, then
  each function, the pure ones inlined into the rest without inlining
  each other), `idolunits_main.id`'s executor run as language `c` (loop
  ids continue from 549, after Idol's), calls to the file's other
  functions named by a crc32 of the definition (C's `effect` statement
  repr included), `tables.apply_c_tables` (a constant array of 8 or more
  entries whose entry j is a candidate's value at j has every read
  rewritten to that term: blake2s's and blake3's IV, blake3's PERM and
  md5's S, from Idol units), and readvars' domains (a read input takes its
  array's type, reads inside an index too). All 1,853 components (625 of
  them C) identical with their domains, and the C table log identical.
- **All of comps.json is Idol's output.** Its 1,795 rows (620 C with
  domains, 1,175 Idol), the input of the store, learning, completion and
  residual search, are exactly what the Idol program prints when it reads
  the library's `.id` and `.c` sources.
- **Fuzz**: 200 random C files per seed (every integer type; suffixed,
  hex, octal and character constants up to 2^64 - 1; casts, shifts,
  unsigned compares, ternaries, `&&` and `||`; arrays and pointer stores;
  pure and impure helpers; constant and data loops; compound assignment
  and increments; constant tables with and without a generator, with an
  `l` suffix that leaves no table, and with an entry past 2^63; the
  statements CF stops at, `do`, `switch`, `break` and `for (;;)`; a type
  only the retry loop declares) through all four stages in both. Seed 20261225: 72,919
  tokens, 719 functions, 702 components; seed 7: 69,658 tokens, 699
  functions, 677 components; seed 99: 68,362 tokens, 715 functions, 731
  components; every one identical.

The CLEAR sources also meet the SPEC census that landed on master
(`gate/spec-census.sh`): all 13 `clear/*.id` files are now at zero in
indent (four spaces), tab, name (503 uppercase and underscore names
lowercased, 296 names with digits spelled out), gap (a type annotation's
colon written tight, `x:i64`) and `@`. What they still use is open by the
census's policy until the native compiler admits SPEC selection, lists
and tables: control words, brackets and braces, and call parentheses.
The pinned compiler (`6c5e9fbf`) refuses SPEC's own forms, so the port
stays on the surface it runs, as Chris said on Dec 25 ("Keep porting").

Each C stage takes Idol about 2 s on the corpus (Python: 1.12 s to
preprocess, 2.83 s to parse, 5.89 s for the whole front end).

Every CLEAR check is rerun (`clear/run.sh`, idol `6c5e9fbf`): all
unchanged but for timings, and `exact/gate_exact.py` is ALL PASS with
90 gates (one new: the C front end).

Not in Idol yet then: the Python front end (done in the round above),
the compiler baseline, and z3's runs that the checks compare against.

## This round: the Idol-language front end entirely in Idol

The components the rest of CLEAR reads for Idol code now come from Idol:
parsing (last round), and now everything after it.

- **Symbolic execution in Idol** (`clear/idolunits_main.id`, about 2,300
  lines, joined after `clear/replay.id`'s library and
  `clear/idolfront_main.id`'s parser). It takes every step
  `exact/units.py` takes from a parsed definition to its components, in
  the same order: pure helpers found in three rounds and inlined (at most
  7 deep, refused when they store, end in a loop atom or do not return);
  assignments substituted; ifs merged into `ite`, an if that returns part
  way into the `ite` of the two results, and the bit-select form of
  `ite`; loops made units of their own with their state and inputs;
  loops a constant decides unrolled (up to 64 steps and a 60,000-node
  tree); arrays a counted loop fills or rings read through their
  schedule; calls to the file's other definitions named by a crc32 of the
  definition's parsed form (Python's `repr`, reproduced byte for byte);
  array reads made read inputs named by a crc32 of their text; and the
  size filters. On all 384 files of idol-lib at 8e2a093 every component
  is identical, character for character: 1,228 of 1,228, with the same
  549 loop ids (`clear/idolunits_check.py`; Idol 2.5 s, Python 1.0 s).
- **The constant-table pass in Idol**: `exact/tables.py`'s concrete
  interpreter (tables as values, calls, its 3,000,000-step budget), its
  generator search (a unit term of one input that reproduces a whole
  table at every index) and `nf.zrange`'s range check, with exact big
  integers (Python's are unbounded; Idol's are 30-bit limbs). 8 tables, 2
  generators (crc32's and crc32c's), 5 reads rewritten, as in Python.
- **The Idol half of comps.json is Idol's output.** Its 1,175 Idol rows,
  the input of the store, learning, completion and residual search, are
  exactly the rows the Idol program prints. comps.json was written with
  the C units in the table pass's candidate pool too, so this also shows
  no C unit changed an Idol component.
- **Fuzz**: 300 random files per seed of the shapes the front end treats
  apart (pure and impure helpers, ifs that return part way, constant,
  data, fill and ring loops, nested loops, bit selects, tables with and
  without a generator, reads inside and outside a table's range, a
  top-level call that fails, one that runs out of the budget). Seeds
  20261225, 7 and 99: every component identical (6,014, 5,876 and 5,649,
  with 3,292, 3,358 and 3,226 loop ids; 139, 130 and 129 tables, of which
  11, 5 and 11 have no generator).
- **A front-end bug the port found.** `units.fold` turned a term with no
  free names into the number `sem.ev` gives it, and `sem.ev` gives a call
  one made-up interpretation. So a call with constant arguments became a
  constant that is not its value: C's `%` is `(call cmod a b)`, and
  `(call cmod 0 4)` became 9121. It happened 65 times in the C front end
  on idol-lib, none of which reached a component. Fixed in both (a call
  stays a call); all 2,035 components of the three languages are the same
  before and after, so nothing downstream changes.
- `clear/replay.id`'s library gains texts kept outside the input string
  (`vfresh`, `tstr`): `fresh` copies the whole input for every new text,
  which a front end making thousands of names cannot afford. Every CLEAR
  program is rerun with it.

Every CLEAR check is rerun (`clear/run.sh`, 1,466 s, idol `6c5e9fbf`):
all unchanged but for timings, and `exact/gate_exact.py` is ALL PASS with
89 gates.

Not in Idol yet: the C front end (it runs gcc's preprocessor, then
pycparser, whose parse errors drive a retry loop that names unknown
types, then its own execution with C's integer types), the Python front
end (CPython's own parser), the compiler baseline, and z3's runs that the
checks compare against.

## This round: the whole-component recheck and the Idol parser in Idol

- **The whole-component recheck runs in Idol.** `exact/synth.py` keeps a
  rewrite only when the whole component, before against after, is proved
  (normal form or z3, 20 s); the previous round left that step in Python.
  Now `clear/synth_main.id` hands every rewritten component to Idol's
  prover (inputs masked to their domains, as synth.py masks them) and
  also replays the rewrite's certificate: every logged step is a
  candidate Idol's prover proved for every value of its inputs, and
  applying them in order to the component must give the rewritten one,
  which proves the whole rewrite by congruence. All 606 certificates
  replay. Idol's prover proves 589 of the 606 components whole, refutes
  none, and leaves 17 (SHA-1, SHA-256, MD5 and murmur3 round loops,
  which z3 settles in its 20 s; at 2 million conflicts a call Idol's CDCL
  had not finished the 17 after 35 minutes). Idol keeps all 606: the 602 synth.py keeps,
  identical, and 4 more synth.py drops because z3 gave up on them (the
  two `color` hsl conversions, jaro score, murmur3 hash.loop1:h), which
  Idol's prover proves whole. Cycles 23,517 to 17,457 (synth.py 17,530).
- **Uninterpreted calls in Idol's solver** (`clear/prove_main.id`). A
  call to a function the component does not define was left undecided;
  now each application is a fresh value tied to every other application
  of the same function by Ackermann's constraints (equal arguments give
  equal results), which is what z3's uninterpreted functions mean. That
  took Idol's whole-component proofs from 552 to 589. The store's 460
  rules, the learning and the completion checks are rerun with it and
  unchanged.
- **The Idol-language front end's parser in Idol**
  (`clear/idolfront_main.id`): idol_defs, iblock and iparse from
  `exact/units.py` (definitions, indentation blocks, while, for, if and
  else, return, assignments and table stores, and the expression grammar
  with Lua 5.3 precedence, hex and zero-padded numbers, dotted names,
  method calls and powers, and every case that stops a statement).
  `clear/idolfront_check.py` compares it with Python on all 384 `.id`
  files of idol-lib at 8e2a093: all 1,134 definitions identical (Idol
  0.97 s), and on 1,187 fuzzed definitions built from the grammar's
  corner cases (seed 20261225): all identical. The symbolic execution
  that turns parsed definitions into components (inlining, loops,
  unrolling, array schedules, tables) is still Python, so the
  components the store reads still come from Python.

Not in Idol yet: that symbolic execution, the C and Python front ends
(which need a C preprocessor and parser, and Python's own parser), the
compiler baseline, and z3's runs that the checks compare against.

## This round: the residual search in Idol, and the store rerun with the prover fix

The last part of the enumeration round that still ran only in Python,
the residual search on what the rules leave, now runs in Idol, and the
store is rerun from scratch with the `exact/rules.py` split fix the
previous round found. Every check below is in `clear/run.sh` and the
gate (`exact/gate_exact.py`: ALL PASS, 87 gates), with idol
`6c5e9fbf` (sha256 `e5da4a8a...14c5`, `results/clear/compiler.txt`).

- **Residual search in Idol** (`clear/synth_main.id`, 1,500 lines, after
  `clear/replay.id`'s library and `clear/ranges.id`). It builds the
  enumeration libraries exactly as `exact/synth.py` does: the same
  sample inputs (Python's MT19937 and `randint`, reproduced), the same
  64-bit semantics, the same two hash tables per behaviour (checked
  equal), the same per-level ordering by (hash, hash, cost, row), and
  looks every residual subterm up. `clear/synth_ref.py` runs the Python
  side of the same plan (`results/clear/synth_ref.txt`). On all 2,952
  subterms Idol finds the same candidate, or none, as Python: 0
  differing. Idol 349 s, Python 1,531 s (the Python run shared the
  machine with other jobs, so its time is an upper bound).
- **Proofs and rewriting in Idol too.** `clear/synth_check.py` loops
  Idol's search, Idol's prover (its own normal form and CDCL solver, no
  z3, 20,000 conflicts a call) and Idol's rewriting until nothing new is
  found (11 passes: 1,205, 556, 236, 105, 45, 19, 9, 5, 3, 1, 0 new
  candidates). It finds all 1,765 candidates `synth.json` records, each
  identical. Idol proves 1,721 of them (137 by trying every value: a
  candidate whose inputs are all 8- or 16-bit variables, up to 2^24
  values, is decided by evaluating it on each), refutes 9 and leaves 35.
  It proves none that z3 refutes and refutes none z3 proves. Its
  rewriting gives all 602 recorded rewrites identically, and 4 more
  Python's whole-function recheck rejects (Idol has no whole recheck
  yet): `color` bench/realize hsl, jaro score and murmur3 hash.loop1:h.
  Cycles 23,517 to 17,460.
- **Idol's solver divides by any constant** (`clear/prove_main.id`,
  `bvdivc`): floored `//` and `%` by a constant that is not a power of
  two were left undecided before; they are now bit-blasted (restoring
  division and sign fixes). 1,500 random `(// a d)` and `(% a d)` rules
  against Python's floored semantics with wrapping: every verdict right.
- **The residual search fits in memory** (`exact/synth.py`). A library
  kept every behaviour key of its last level; the 19-leaf one held 4.2 GB
  and the store rerun ran out at 13.6 GB. It now keeps terms only for
  the keys some subterm asks for, and counts every behaviour without
  keeping it: 1.3 GB for that library, 3.3 GB for the largest (26
  leaves). A test (`library_wanted`) checks the two give the same
  answers, and a rerun of `synth.py` gives every rewrite as committed.
  `synth.json` gains a `candidates` list (all 2,202, before proof); its
  stats now count each library once (1,001, was 2,026 counting
  rebuilds).
- **The store's last stage fits in memory.** The rerun was killed at
  12.7 GB in its last stage. Stage marks (`stage`, RSS and seconds on
  stderr) put it in the loop-matching feedback, and running each of the
  609 loop pairs alone under a 2.5 GB watchdog found 2 (CRC-style loops,
  23 KB terms) where `exact/nf.py` built atom keys far past its 200,000
  character limit before checking it. The limit is now checked as each
  key is built: both pairs give no key in 0.01 s at 48 MB (they did not
  have one before either: the final key would have been over the limit).
  Python's normal form still agrees with Idol's on all 23,932 recorded
  pairs and 6,000 random ones.
- **The store can resume before its last stage.** With `STORE_STAGE`
  set, `store.py` writes its state after completion as plain JSON (no
  pickle), and `--finish-from FILE` runs the last stage alone. The rerun
  saved it after 1 h 51 min; the last stage then ran alone in 26 min,
  peak 0.7 GB. `store_run.json` records 8,230 s for the whole run.

**The store, rerun with the split fix and deterministic orders.**
`store_sealed.json` is byte for byte as committed. The rules change:
round 0 learns 35 + 86 rules (was 34 + 86: the rule z3 wrongly refuted
now gets in), the corpus fixpoint has 136 rules (was 135), completion
finds 2,979 overlaps, 1,603 probes, 1,226 diverging, 1,335 steps, adds
324 rules (136 to 460, was 288 to 423) and leaves 746 diverging (was
777). Loop matching feedback: 6 proved, 21 refuted, 582 undecided (was
5, 20, 584; the solver's 20 s timeout moves these by a few between
runs). Routes: 144 frontier routes (was 145); appending the 324
completion rules improves the best route for 12 of the 73 equalities
(was 3); 29,200 and 1,039,170 selections agree. Every number in the
rounds below that counts store rules (423, 288, 135, 2,953 and the
like) is from the earlier store; the gate checks these new ones.

**Idol now matches the store exactly.** On the new store Idol's learner
gives learn()'s 35 and 86 rules in the same order, with no extra rule.
Idol's completion gives the same counts and all 324 rules in the same
order (store.py now breaks ties by cost, then text, as Idol does), plus
one more z3 cannot settle: `(- (^ (- ?0 (* ?0 ?0)) $0) (- ?0 (* ?0
?0))) -> (- (#t id $0) (<< (#t dec $0) (#t id $0)))` under pow2 and
lowmask on $0 ($0 can only be 1, and x - x^2 is always even, so both
sides are 1); z3 says unknown at 3 s and 8 s. Idol proves all 460 store
rules in 13.1 s, replays all 73 certificates, and rewrites all 1,795
components as store.py does (6.3 s against 540 s). Idol's completion
takes 118 s, store.py's 778 s.

Not in Idol yet: the front ends (the Idol, C and Python parsers in
`exact/units.py`), the compilers' baseline, z3's own runs that the
checks compare against, and the whole-function recheck after rewriting.

## This round: the store's search in Idol (rewriting, rule learning and completion)

The store search (`exact/store.py`) rewrites components with its rules
under several strategies, learns new rules from proved steps and
completes the rules against their own overlaps. All three
now run in Idol too, and the gate checks them against the Python. The
front ends stay Python: `clear/comps_export.py` writes what they parse
(every component with its variable domains, `results/clear/comps.json`,
and the steps round 0 learns from, `learn_steps.json`), and the Idol
programs read only those files and `results/store/store.json`.

- **Rewriting** (`clear/store_main.id`, with the matcher and rule
  loader of `clear/replay.id` and the range library `clear/ranges.id`).
  For all 1,795 components (796 sealed, 999 learning) it gives the same
  derivation as store.py's derive, step for step (path, rule, swap),
  the same final term, and the same cost under all nine strategies
  (bottom-up cheapest, and bottom-up and top-down first-in-order under
  the store's order, its reverse and two shuffles). It reproduces the
  recorded run: sealed cycles 6,529 before and 4,471 after, 0
  order-dependent components, the 73 sealed rewrites with their 1,357
  rule steps and 594 orientations, each certificate identical to
  `store_sealed.json`. Idol takes 5.2 s, the Python 401.6 s.
- **Range premises** (`clear/ranges.id`). A rule premise can bound a
  hole's integer range under the component's domains; Idol computes it
  with exact big integers, as `exact/nf.py` zrange does with Python's.
  No component reaches one in rewriting, so `clear/store_check.py` also
  compares 11,905 ranges directly (every subterm of every component under
  its domains, and 3,000 random pieces over every domain): all agree.
  The first run did not: a literal past 64 bits
  (14514072000185962306, in a hash in idol-lib) was read wrapped. Idol
  now reads every literal exactly.
- **Rule learning** (`clear/learn_main.id`). Steps are generalized
  (shared pieces become holes, constants parameters or literals),
  grouped by shape, fitted to templates, given the premise pool learn()
  builds (pow2, pos, shift, lowmask, eqp, andzero, range), and turned
  into the same tries, in the same order: all 9,213 tries of round 0
  (4,233 from the enumeration steps, 4,980 from the compiler misses)
  are identical to learn()'s. Idol's prover then decides them,
  skipping a group's later tries once one is proved, and Idol keeps each
  group's first proved try. It learns all 120 rules round 0 recorded,
  with the same text and instance counts, in 127 s; learn() with z3
  took 945 s here.
- **It learns one rule z3 missed, and that found a bug in
  `exact/rules.py`.** `(% (- (- ?0 ?1) $0) $1) -> (& (#t dec $1) (~ (- ?1
  ?0)))` under pow2, pos, shift and lowmask on $0, pow2 and pos on $1 and
  andzero($0, $1) is true ($0 can only be 1, and the rest is the low bits
  of a power-of-two modulus). learn() splits pow2 parameters into their
  63 values and proved each case with z3, but dropped every premise on a
  split parameter instead of skipping the values that break it: with
  $0 = 4 (not a low mask) the case is false, so z3 refuted a true rule.
  Checked case by case with z3: every value meeting the premises is
  proved, $0 = 4 is refuted. With the split fixed to skip such values,
  learn() learns the same 35 and 86 rules as Idol, in the same order.
  The fix changes what the store learns, so it lands with a full store
  rerun in its own change; the store results here are still the
  recorded ones.

- **Completion** (`clear/complete_main.id`, after `clear/rewrite.id`,
  the rewriting library split out of `store_main.id`). From the 135
  rules the store has before completion, Idol finds every critical
  overlap of two rules, instantiates each as store.py does (drawing
  constants with Python's own generator: MT19937 seeded as
  `random.Random(0)`, `getrandbits` and rejection sampling, reproduced
  in Idol), rewrites the probes under the nine strategies and keeps the
  steps from the smallest diverging subterm. Every count equals the
  recorded run: 2,953 overlaps, 1,569 probes, 1,205 diverging, 1,309
  steps. `learn_main.id` and Idol's prover then learn from those steps:
  all 288 rules completion recorded, plus one more of the same kind z3
  wrongly refuted above (`(- (^ (- ?0 (* ?0 ?0)) $0) (- ?0 (* ?0 ?0)))
  -> (| (neg (#t dec $0)) (#t id $0))` under pow2 and lowmask on $0).
  With the completed store Idol leaves 777 probes diverging, as
  recorded. It all takes 127 s in Idol; completion took 827 s in the
  recorded run. The learned rules come out in a slightly different order
  (23 adjacent swaps): store.py took the smallest diverging subterm and
  the costlier normal forms in set order, which depends on Python's
  string hashing; Idol breaks ties by cost, then text. store.py gets the
  same order in the change that fixes the split.
- **The store's last stage fits in memory.** The full rerun of
  store.py ran out of memory (14 GB) in its final stage. The synthesis
  library cache now keeps one library instead of three and the stage
  drops the rewrite index before it starts; a rerun of that stage alone
  peaks at 7.0 GB and writes `store.json` and `store_sealed.json` byte
  for byte as committed (`store_run.json` differs only in wall times and
  in the solver-timed loop count, 5/20/584 recorded against 4/17/588).

Not in Idol yet: the residual search on what the rules leave (the
enumeration library, numpy, and its PCG64 hashing). That round still
runs in Python.

## This round: Python-language terms in Idol's normal form

`clear/nf.id` now decides Python-language terms too (`py`, `py%`,
`py//`, `py>>`, `py<<`, `pyite`, `pycall`, `pyidx`, the comparisons),
the last part of `exact/nf.py` it left undecided. It carries exact
big integers (sign and base-2^30 limbs, written in Idol) and integer
polynomials over them, with the same atoms and the same range analysis
as `exact/nf.py`, so a Python operator becomes the 64-bit one only
where the dividend's integer value is its 64-bit value.

- **On the 23,932 recorded pairs, Idol now leaves none undecided** (it
  left 1,200 before). It agrees with `exact/nf.py` on all 23,835 that
  both decide, with no equal against different. Idol alone decides 97,
  14 of them equal, every one a sealed rewrite already proved another
  way. Python alone decides none. Idol takes 0.68 s, Python 27.4 s.
- **The fuzz found two bugs in `exact/nf.py`, both fixed.**
  `clear/nf_fuzz.py` now adds 1,500 random Python-term pairs (constants
  past 64 bits such as 2^70 + 3 and 10^25, every Python operator) to its
  1,500 modular pairs, and evaluates every pair Idol calls equal at 64
  points with `exact/sem.py`. It found that `exact/nf.py` mapped
  `py>>` by 64 or more to Idol's `>>`, which takes the amount mod 64:
  `(py (| x x))` and `(py (py>> x 64))` got one normal form, though
  Python's x >> 64 is the sign of x. That was a false equal; a right
  shift now maps only below 64. It also found that a mask constant past
  64 bits crashed `exact/nf.py`. After both fixes, seed 20261218 and
  seeds 1 to 5 each give 6,000 of 6,000 verdicts the same, no conflict,
  and no equal pair whose values differ. The normal-form fuzz against
  the solver (7,139 pairs it calls equal) still finds none wrong.
- **Review of PR 17 (Codex) found a false equal in the port, fixed.**
  `clear/nf.id` narrowed the width of a Python right shift as if it were
  the 64-bit one, so `(py (& (py>> 1 -1) x))` came out equal to 0 though
  Python's shift by -1 is not a shift by 63. Only the 64-bit shift
  narrows now, as in `exact/nf.py`. The fuzz now draws count -1 too,
  which crashed `exact/nf.py` on a negative Python left shift (Python
  raises there); both sides now leave such a term undecided. Seeds
  20261218 and 1 to 5 again give 6,000 of 6,000 verdicts the same.

## This round: the store's rules proved in Idol, with no z3

The rules the store learned were each proved by z3 (`exact/rules.py`).
Idol now proves all of them itself (`clear/prove_main.id`, run with
`clear/nf.id` as one program by `clear/run.sh`; `clear/prove_check.py`
checks it). Per rule it applies equal-parameter premises by renaming,
writes andzero(a, b) as b & ~a (which ranges over exactly the values with
a & b = 0), and splits every parameter that a premise confines to a
finite set (a power of two, a low mask, a shift amount, or a parameter
read only as a shift amount, which shifts take mod 64), keeping only the
values every one of its premises allows, up to 4,096 cases. Each case is
tried with Idol's normal form first; a case the normal form leaves open
goes to a CDCL SAT solver written in Idol (`clear/prove_main.id`): both
sides are bit-blasted to a hash-consed and-inverter graph with the same
64-bit semantics as `exact/bv.py` (wrapping arithmetic, shifts mod 64,
arithmetic right shift, floored // and % by powers of two), every
premise the case leaves open is added as a constraint, and the miter is
solved with 1UIP clause learning, activity ordering and phase saving.

- **All 423 rules proved, in 11.5 s.** z3 proves the same 423 in 51.2 s
  on this machine. 9 rules close in the normal form with every
  parameter symbolic, 80 in the solver with every parameter symbolic,
  the rest by case split (82,656 cases, 47,166 of them sent to the
  solver).
- **It proves nothing false.** 403 seeded mutants of the rules (an
  operator on the right changed, a template changed, a hole renamed, a
  premise dropped; seed 20261218) and 2 false rules found in review went
  to both Idol and z3. z3 refutes 360: Idol proves none of them and
  refutes 357 itself with a counterexample. z3 proves 45: Idol proves
  all 45 and refutes none. The review find (Codex, PR 16): a parameter
  read only as a shift amount is split over its residues 0..63, and the
  first version checked premises such as pos against the residue, so
  (1 << s) & 1 = 0 under s > 0 came out proved though s = 64 breaks it.
  Residues are no longer filtered by premises, a parameter under
  andzero is never split this way, and that rule is now a fixed control.
- Making the normal form see x % 1 = 0 and x // 1 = x (2^0 counted as a
  power of two, in `exact/nf.py` and `clear/nf.id` alike) was part of
  this. The normal-form fuzz against the solver reruns with 3,525 and
  3,614 equal pairs (3,345 and 3,431 before), every one confirmed.

The store search itself still runs in Python, and it still calls z3
when it learns a rule; Idol now re-proves every rule it learned.

## This round: the checker, the route selector and the prover in Idol's native CLEAR

Chris asked for everything to work end to end in Idol's native
computer logic execution and automated reasoning system (CLEAR),
keeping the Lean code. The three parts a reader has to trust now run as
Idol programs (`clear/`), compiled by the Idol compiler that
`sh gate/driverrelease.sh --kit DIR` builds from Idol's own seed at
clpi/idol 6c5e9fbf (no Zig, no Python; binary sha256 recorded in
`results/clear/compiler.txt`). The Python versions stay and run beside
them, and the gate requires both to give the same answers.
`IDOL_BIN=... sh clear/run.sh` reruns all of it.

- **Certificate replay** (`clear/replay.id`, 938 lines). Reads
  `store.json` and `store_sealed.json` as JSON, rebuilds the 423 rules
  with their premises and right-hand templates, and replays every
  certificate step by step on hash-consed terms. Result: 73 of 73
  certificates and all 1,357 steps replay, the same count
  `exact/replay.py` gives. 47 tampered certificates (a step dropped,
  another rule, the swap flag flipped, a deeper path, a premise or
  template changed, operands swapped) are all rejected, at exactly the
  rewrites Python rejects. It takes 0.24 s; Python takes 0.15 to 0.19 s
  on the same machine, so Idol is not faster here.
- **Proof-route frontier and selection** (`clear/routes.id`, 621
  lines). Both families: the 73 term equalities (854 routes) and the
  2,585 Lean theorems from idol-theorems 890397d (4,480 routes). It
  computes the Pareto frontier, checks that appending routes in file
  order and five shuffles gives the cold frontier, and runs every
  selection `exact/route_store.py` runs (200 random weightings, all 720
  lexicographic orders, the Lean bounds). All 14 checksums match
  route_store.py's; 2,450,530 selections agree. Idol takes about
  0.47 s, route_store.py 10.4 s.
- **Exact normal-form prover** (`clear/nf.id`, 1,363 lines). A port of
  `exact/nf.py`: polynomials over Z/2^64 in falling-factorial canonical
  form, low-bit and shift atoms, and/or/xor atoms, the in-range integer
  polynomial, and the width and range analysis. On 23,932 pairs (every
  synthesis step, the sealed store and rules rewrites, the compiler
  misses and the undecided loop pairs) it never says equal where Python
  says different or the reverse. Both decide 22,727 the same way. Idol
  alone decides 51, 14 of them equal, all on recorded sealed rewrites
  where Python's normal form ran past 5 GiB. Python alone decided 1,154,
  all Python-language terms (`py`, `py%`, `pycall`) that need exact big
  integers; the next round ports those (see above). Idol took 0.48 s,
  Python 23 s. A review of PR 15 found that adding two coefficients mod m could
  wrap past 2^63 - 1 and give a false equal; additions now subtract m in
  wrapping arithmetic instead of reducing a wrapped sum, and
  `clear/nf_fuzz.py` checks 3,000 random pairs with moduli up to
  2^63 - 1 against `exact/nf.py` (13 wrong verdicts before the fix, 0
  after).

Not in Idol yet: the store search itself (`exact/store.py`; its
rewriting and rule learning came later, see above), the `range` premise
in the replayer (refused, and no certificate uses it; the rule prover
handles it), and the C and Python front ends.
Python-language terms came next (see above). The Lean
proofs in `../proof` are unchanged.

The pickled unit cache and the store checkpoint are gone (Chris:
"It can go"). Every run parses its sources again; the test `no_pickle`
fails if `pickle`, `marshal.load` or `shelve` comes back.

## This round: proof routes, and compiler misses on the code that exists

**Every proof route, chosen on the fly** (`exact/routes.py`,
`results/routes/routes.json`). The store proves each sealed rewrite by
one derivation. That is one route among several, and this keeps them
all: derivations under ten strategies (bottom-up and top-down, cheapest
rule first or first rule in five orders), the normal form, and the
64-bit solver on the whole term. Each route carries a measured cost
vector: the target's cycles, rule steps, distinct rules, time to check
it from its certificate alone, certificate bytes, and what it trusts
(replayed rules only, the normal form, or the solver). Selection is a
parameter: any weight vector, any lexicographic order of the axes, or
bounds on some axes then weights on the rest, all made over the stored
Pareto frontier, so reweighting re-selects without proving anything
again. Routes are appended, never replaced: when rules are appended,
only the equalities whose runs visited an operator one of the new rules
can match are searched again, and their new routes join the old.

On the 73 sealed rewrites: 854 routes (740 derivations, 65 by normal
form, 49 by the solver; the solver count moves by one between runs, as a
20 s timeout does with load). The frontier holds 145 of them. Every
weighting and every lexicographic order tried (200 of each per equality,
29,200 selections) picks from the frontier exactly what it picks from
all routes, at about 13 microseconds per equality. Appending the 288
completion rules to the 135 corpus rules re-searches the 69 equalities
they can touch; the saved routes then equal a cold search with all 423
rules plus the old routes, and the best route under a fixed weighting
improves for 3 of the 73.

**One route store for term rewrites and Lean theorems**
(`exact/route_store.py`, `results/route_store/`). The same store and
selector also hold the Lean theorems' proof routes that the idol-theorems
route search recorded (2,585 theorems, 4,480 routes from 9 methods,
copied in from its receipts at commit 890397d, sha256 recorded). An axis
is a name with an order: a number, or a set where a subset is better (the
axioms a Lean proof uses), so "only the gates' three axioms" or "no
axioms at all" is a bound like any other. Routes arrive one at a time and
only the frontier is kept; in the methods' own order and in 20 random
orders the kept frontier equals the frontier of all routes, for every
theorem and every rewrite. 1,039,170 Lean selections (weights, orders and
the two axiom bounds) and 29,200 term selections agree with full search,
at about 9 and 24 microseconds per equality. The Lean frontier holds
3,197 distinct costs; counted with routes that tie a frontier cost it is
3,685, exactly the count idol-theorems reports, so two separate
implementations agree. 563 theorems have an axiom-free route, and for 37
of them the current proof uses an axiom it does not need.

What this does not show: here every strategy reaches the same target
(the store is confluent on this code), and derivations differ only in
certificate size and order, not in step count, so the real choice is
between a replayed derivation (trusts only the rules, larger), the
normal form, and the solver (trusts Z3, about 100 ms to check). No route
on these frontiers is out of reach of positive weights, so the
lexicographic and bounded selections are not needed yet. Lean routes come
from idol-theorems' recorded receipts: the Lean toolchain cannot be
fetched in this container, so they are selected here but not re-checked
here.

**Compiler misses on real code** (`exact/corpus_cc.py`,
`results/corpus/corpus.json`). Discovery over abstract terms found 585
rewrites both compilers miss, but only 4 of them fire on the sealed
code. So this starts from the code: every operator subterm of every Idol
and C component with at most three inputs is a target, every term of at
most three operators over its inputs and constants with the same
behaviour on the samples is a candidate (up to eight per subterm), and
both are compiled by gcc 13.3 and clang 18.1 at `-O2` before anything is
proved. A candidate must be smaller under both compilers and faster under
llvm-mca under both, then proved for every input of its domain, then
timed inlined in a loop over the same inputs, with the loop sums
compared.

Inputs: idol-lib at 8e2a093 (Idol and C), and the C in clpi/software
(05bdb65), clpi/idol-eyes (48ca231) and
clpi/software-redundant-compute-expands (c9e388c). Of 3,301 subterms,
2,384 have equal forms; 21 candidates are smaller
under both compilers, 11 also faster under llvm-mca, and 4 are proved
(30 the solver cannot decide in 60 s, 1 refuted). llvm-mca reads each
function whole, every block up to its end, scored as one straight line
(an upper bound when it branches). One library ran out of memory during
enumeration and is left out (1 subterm). Gcc and clang at `-O2` already
find nearly everything within three operators on this code. The four
they miss:

- `base45` (C): `(b0*256 + b1) % 2025 % 45` with byte inputs is
  `(b1 + (b0 << 8)) % 45` (45 divides 2025). Gcc 20 to 15 instructions,
  clang 20 to 7; timed, gcc 1.44 to 0.97 ns per element, clang 1.30 to
  0.78.
- `bloom` (C): sign-extending a 32-bit `n` and a masked bit and adding is
  `n + (v & 1)` for an `int32` `n`. Gcc 0.41 to 0.32 ns; clang unchanged
  (0.356 to 0.361).
- `weekday` (Idol, `date.id`): `(z+4) - ((z+4)//7)*7` is `(z+4) % 7 & 7`
  under floored division. Clang 1.29 to 1.07 ns; gcc is slower, 5.35 to
  5.58, though it compiles to fewer instructions and llvm-mca scores it
  faster. Not a win under gcc.
- `half` (C): `(int32)((b >> 23) & 255)` for a `uint32` `b` is
  `(b >> 23) & 255`. Gcc 0.27 to 0.19 ns; clang unchanged.

Across the four, gcc goes 7.47 to 7.07 ns per element and clang 3.10 to
2.37; the loop sums agree for all four under both compilers.

## This round: rules no compiler has, a store that stops where it can, rebuilt from scratch

Every number in this section is from one rebuild of the whole pipeline
(`run.sh`, then `exact/run_exact.sh`) at idol-lib `8e2a093` with C and
Python roots in clpi/software, idol-eyes and
software-redundant-compute-expands; `gate_exact.py` reports ALL PASS.
Sections below this one were measured at older pins and corpora (688
sealed components then, 796 now), so their totals do not compare
directly with these.

**Two semantic bugs fixed first.** Idol's `//` and `%` are floored (the
remainder takes the divisor's sign, idol's `docs/rulings.md`); the
prover, the evaluator, the superoptimizer, the compiler twins and wsat
had a Euclidean remainder (never negative). They now agree with Idol in
all seven places, including `INT64_MIN // -1` wrapping. Separately, the
superoptimizer's behaviour hash multiplied by odd constants whose low
bits matched, so all 64 constant multipliers hashed alike and most of
them were never tried; it now mixes each sample with splitmix64 before
summing.

**Rules nobody wrote** (`exact/discover.py`, `results/discover/`). Every
term over two variables with up to three operators and the constants 0,
1, 2, 3, -1 and 63 is enumerated (88,663 behaviours, 43,475 candidate
equalities), each proved at 64 bits (43,232 proved, 155 refuted, 88
undecided), and both sides compiled by gcc 13.3 and clang 18.1 at `-O2`
and scored by llvm-mca. 585 are missed by both compilers: the left side
costs both of them more instructions and a slower llvm-mca score than the
right (2,078 more are missed by one compiler only). For example both
compile `(a + 2) & (a & 3)` to three or four instructions where the equal
`a & 1` takes two. A generating set of 491 of the
585 implies the rest. The store learns them with premises (86 rules), and
on the sealed half 4 of them fire, in 6 rewrites (86 steps): little,
because that code rarely contains the shapes.

**The store** (`exact/store.py`). Grown on the learning half: round 1
adds 14 rules, round 2 adds 1, round 3 adds none (fixpoint at 135).
Commutative nodes are matched in one fixed orientation (constants last)
and every swap is a step in the certificate, so a replayer checks it.

*Completion, and where it does not converge.* Every critical overlap of
the store's own rules (2,953 overlaps, 1,569 instances where both rules
fire) is normalized under the nine strategies; 1,205 reach normal forms
of different cost. One completion pass learns 288 proved rules from
them (135 to 423) and the blocking instances fall to 777. A second pass
does not converge: over the 470 rules of an earlier run it found 62,729
overlaps and added 600 rules in 2,727 s before the process died.
So completion is one bounded pass after the corpus fixpoint, and the
gate requires that pass to leave fewer blocking overlaps than it found.
The store is confluent on the code it is used on (0 of 796 sealed
components reach normal forms of different cost under any strategy), not
on its own rule set.

| Sealed half, 796 components (6,529 cycles) | Cycles after | Time |
|---|---|---|
| Enumeration alone | 4,562 | 2,294.7 s |
| Rules learned from enumeration alone (34) | 4,843 | seconds |
| Those rules, then enumeration | 3,980 | |
| Store alone, every rewrite proved by its derivation | **4,471** | seconds |
| Store, then enumeration on what it leaves | **3,611** | 1,254.2 s |

Every counted output is proved: the store's 73 rewrites by derivations
of 1,357 rule steps and 594 orientation steps, replayed by
`exact/replay.py` from the saved files alone (4 of them the solver
cannot decide as whole terms); the search's part checked whole against
the store's output (268 checked, 0 rejected). Compiled at `-O2`, the
store's rewrites go gcc 1,430 to 1,341 and clang 1,222 to 1,106
instructions, none kept larger.

**Fed back into loop matching.** Loop matching now writes the pairs it
could not decide (`results/loops/loops_undecided.jsonl`). The solver
timeout there sat on an edge: the SHA-1 schedule proof takes 3 to 5 s
against a 3 s budget, so on a slower machine the match vanished. A
verdict that timed out after using most of its budget is retried once at
20 s; the SHA-1 join and its array schedule are proved again. Of 609
undecided pairs, the store's normal forms decide 25 (5 equal, 20
refuted).

**Into Idol** (`exact/idol_rules.py`, `results/idol_rules.json`). Each
rule aimed at a bench loss is proved with the same prover and applied to
the kernel's source; the self-host driver compiles both versions, the
printed results are compared, and each is timed (best of 7) beside
clang and gcc `-O2` on the C twin. At idol `2f54d4b` the xor rule took
`xsft` from 73.8 to 32.1 ms (clang 41.0, gcc 40.9). At idol `395622d`
(current main) the driver already does this itself: 26.1 ms as written,
27.1 with the rule, against clang 34.2 and gcc 38.2, so the rule is not
offered. A rule no bench kernel uses is reported as unmeasured, not
offered. `mod_from_div` (remainder from a quotient already in hand) is
not offered either: the solver cannot close it in 60 s and it is slower
on `divd`.

**Restarts.** A store run takes about 2.5 hours. It used to save a
pickled checkpoint after each stage and resume from it; that checkpoint
and the pickled unit cache are removed (Chris, 2026-12-17), so nothing
is ever loaded from a file the run did not write itself, and a killed
run starts over. The test `no_pickle` fails if any code here reads or
writes a pickle again.

**Not established.** Compiled results count instructions, not time,
except the Idol bench rows. Discovery stops at three operators and two
variables. Completion is bounded, not closed. The Lean gates
(`proof/`, `composition/`) were not rerun in this container: the Lean
toolchain host is not reachable here; nothing under them changed.

## This round: one rule store, grown from its own proofs to a fixpoint

`exact/store.py` puts every kind of equality the thesis proves in one
store (`results/store/store.json`): 23 term rules (proved in 64-bit
bit-vectors for every value meeting their premises), the 12 instruction
rules the composition engine learned (each a named Lean theorem, with the
file's hash) and the 188 unit equalities of loop and function matching.
Every entry records its proof and where it came from. Term and
instruction rules are used through the same forcing contract.

**Grown from its own results.** Starting from the rules learned from
enumeration (20, with a wider premise language than before: a constant
that is a low mask, two constants with no bit in common), each round
does two things on the learning half only:

1. *Completion.* Every component is normalized under nine strategies
   (bottom-up and top-down, the first applicable rule in four orders, and
   the cheapest applicable rule). Where normal forms differ in cost, the
   smallest subterm where they start to differ gives a step, costlier
   form to cheapest, which is generalized and proved like any other. Two
   rules came from this, for example `(x + c) & m -> x & m` when `m` is a
   low mask and `c & m = 0`, which neither enumeration step showed alone.
2. *Residual search.* Enumeration runs only on what the store leaves,
   and what it proves is learned again (one more rule).

The second round adds nothing: the store is at its fixpoint, with 23
term rules. On the sealed half no component reaches normal forms of
different cost under any of the nine strategies (0 of 688).

**Proved by derivation, not by search.** Each rewritten sealed component
carries its derivation, every step a path, the subterm, the result and
the rule. A replayer checks each step with nothing but that rule's
schema (the premises hold for that exact instance, the forced value is
the step's result) and that the steps lead to the claimed term; since
each rule is proved for every value meeting its premises, a replayed
derivation is a proof. 88 components, 8,777 steps, all replayed, none
disagreeing on random inputs. The certificates are saved as a path and a
rule id per step (`results/store/store_sealed.json`), and
`exact/replay.py` replays all of them from the saved files alone, with
no solver and nothing from the run that wrote them; a gate runs it. Three of them the solver could not decide
as whole terms in 20 s; their derivations prove them, which is why the
sealed totals are higher than in the last round.

| Sealed half, 688 components (13,286 cycles) | Cycles after | Time |
|---|---|---|
| Enumeration alone (same code) | 11,110 | 813.5 s |
| Store alone, every rewrite proved by its derivation | **4,985** | seconds |
| Store, then enumeration on what it leaves | **4,654** | 505.5 s |

The search's part of the last row is proved against the store's output
(169 checked, 0 rejected) and the store's part by its derivation. (The
last round withdrew an unchecked 4,654 from 15 rules; the same total now
comes from 23 rules with every output proved.)

**Compiled** (`results/store/cc_store.json`): 65 of the 88 compile as C;
after the no-loss selection (64 kept) gcc -O2 goes 1,799 to 1,561
instructions and clang -O2 1,627 to 1,382, none larger, 0 random-input
disagreements.

**Fed back into loop matching.** Of 334 component pairs that loop and
function matching could not decide (solver timeout), the store's
normal forms decide 21: one now proves equal, 20 are now refuted. 313
stay undecided.

What did not move: growing the store did not lower the sealed cycles
(4,985 with the round-0 rules and with the final ones); the rules it
added close order dependences and specific shapes that occur on the
learning half. The term rules are still mostly power-of-two strength
reductions and masks, and the instruction rules do not compose with the
term rules (different semantics; they share the store and the contract,
not a rewrite). Compiled results count instructions, not time.

## This round: proved rules replace search, on code they never saw

Enumeration (`exact/synth.py`) searches every subterm of every component
for a cheaper equal term, up to three operators. Here search is the
fallback, not the method (`exact/rules.py`, through the forcing contract
in `exact/forcing.py`).

1. **Learn.** The components are split in two by a hash of their site.
   On the learning half only, every proved rewrite step of the earlier
   synthesis run is anti-unified with the others of its shape; a group
   becomes a rule only if the general rule, with its premises (`pow2`,
   an equality between constants), is proved by the normal form or the
   solver. 1,212 steps gave 50 groups and 20 rules: 12 strength
   reductions, 5 bitwise and 3 arithmetic identities (15 before the
   premise language gained low masks and disjoint constants).
2. **Use.** Each rule is a schema; its certificate pins every hole once,
   so a use is extraction plus a check of its premises in that term's own
   context, never a search. An ambiguous match answers UNKNOWN and is
   left alone. On the sealed half: 13,148 uses forced, 1,916 refused by
   a premise, 2,890 UNKNOWN, and 130,755 tries where the pattern did not
   fit at all.
3. **Check.** Every rewritten component is proved equal to its original
   as a whole (73 by normal form, 12 by solver; 3 the prover could not
   decide were dropped) and agrees on random inputs.

| Sealed half, 688 components (13,286 cycles) | Cycles after | Time |
|---|---|---|
| Enumeration alone | 11,110 | 813.5 s |
| Learned rules alone | 5,928 (85 components) | 1.4 s |
| Rules, then enumeration on what they leave | **5,884** | 670.2 s |

Every output counted in either row is proved equal to its original
component as a whole and agrees on random inputs; an output that is not
is replaced by the original, and that checking is inside both times
(enumeration alone: 153 checked, 2 rejected; rules then enumeration: 169
checked, 5 rejected). The rejected outputs are ones the solver cannot
decide as whole terms; the store below proves them by their derivations. An earlier count of 4,654 skipped this check and
is withdrawn: the rejected outputs were where most of its extra saving
came from.

Per component, rules alone beat enumeration on 45 and lose on 85; 16
components only rules rewrite, 82 only enumeration rewrites. Rules then
enumeration has fewer cycles and takes less time than enumeration
alone, but adds little over rules alone (5,884 against 5,928): on these
components the proved rules carry nearly all of the saving.

**Compiled** (`results/rules/cc_rules.json`): 64 of the 85 rewritten
components compile as C. After the no-loss selection (63 kept) gcc -O2
goes 1,747 to 1,517 instructions and clang -O2 1,587 to 1,350, no kept
component larger, 0 random-input disagreements. On the 50 components
both methods rewrote and both compile, the rule versions take 1,228
instructions under gcc against enumeration's 1,316 (never more), and
1,134 against 1,274 under clang (5 components larger than enumeration's).

What the savings are: almost all of it is Idol's floor division and
modulo by a power of two (the CRC loops above all) becoming a shift or a
mask. A C compiler cannot do that for a signed truncating division
without a fix-up, so the gain is real for Idol compiled through C; C
components gain little. Cycles come from the latency model; under the
compilers only instructions were counted, not time.

## This round: array schedules, SHA-1, Python's CRC, and the compilers as baseline

**Arrays a loop rewrites, as schedules** (`exact/units.py`, `array_state`).
A loop that stores into an array it reads is read two ways. A *fill*
stores `A[i + o]` at the counter itself; a *ring* keeps the last `L`
entries of a sequence in `L` slots, storing slot `i % L` under the guard
`i >= L`. Either way the stores define one sequence `S`, and each read of
an earlier slot is a read of `S` at a known distance back, so the loop's
value is a recurrence over `S` and the array leaves the state. That the
ring reads what it claims is proved once in `../proof/Arrays.lean`
(`slotne`: two indices less than `L` apart sit in different slots;
`ringwindow`: one store keeps the window of the last `L` entries;
`ringread`, `ringnow`: the reads before and after the store).

**SHA-1, whole loop and schedule.** Idol's round loop (`sha1.id`,
`digest`) keeps a 16-word ring; the C realization (`realize.c`, `block`)
fills all 80 words first. The round loops are one whole loop, guard
included, under the counter ranges, and `check_schedules` proves that
the ring's stored value and the fill loop's are one recurrence on every
index 16..79, each earlier word read as a 32-bit word as C's type says,
with Idol's words shown to stay 32-bit. The first 16 words line up as
message reads, as SHA-256's did. A schedule with the wrong rotation
(by 2, not 1) is refuted.

**Python's CRC reference** (`verify.py`, `crc`) iterates the bytes of
its input with no type. The loop is now read as a counter over the
sequence, and a match where only bytes keep both sides equal is tried
with each read below 256 and kept with that precondition stated. It
joins Idol's table loop and C's bit loop, both state variables, given
the CRC state below 2^63 and each input byte below 256.

**The compilers as baseline** (`exact/cmp_cc.py`). For each component
synthesis rewrote, the original and the rewritten term are emitted as C
with the term language's exact 64-bit semantics and compiled by gcc
13.3 and clang 18.1 at `-O2`; instructions are counted per function.
Idol's division (floored: the remainder takes the divisor's sign, as
idol's docs/rulings.md has it) has no C operator, so it is written two ways and each function keeps its smaller count: the
compilers get their best case. An earlier spelling cost gcc up to three
times the instructions on `x // 10` and would have flattered the
rewrites; it is gone. Both spellings agree with the semantics on 5,225
edge and random pairs. A second C file runs both versions on 200 inputs
each and requires equal results.

| Compiler | Components | Fewer after rewrite | Same | More | Instructions before | After (all) | After (no-loss selection) |
|---|---|---|---|---|---|---|---|
| gcc 13.3 -O2 | 251 | 61 | 179 | 11 | 4,745 | 4,493 | 4,463 (6% fewer) |
| clang 18.1 -O2 | 251 | 28 | 218 | 5 | 4,238 | 3,926 | 3,951 (7% fewer) |

Random-input disagreements: 0 under both compilers.

What this says, honestly:

- **Most rewrites the compilers already make.** 218 of 251 components
  compile to the same instruction count under clang either way: the
  strength reductions and C type masks that dominate the synthesis
  savings are found by clang on its own.
- **Some they do not.** Under clang, 23 Idol components and 5 C ones get
  smaller. The largest are Idol floor division and remainder by powers
  of two (`j // 16` to `j >> 4`, `x % 2^k` to a mask), which neither
  compiler derives from Idol's division semantics in either spelling: MD5's
  round term (232 to 174 instructions under clang), the half-float
  conversion and adler32's combine.
- **Some rewrites make code worse.** 5 under clang and 11 under gcc
  compile larger, for example where a rewrite breaks the rotate idiom the
  compiler recognizes (SHA-256's `(e << (32 - 6))`). The no-loss
  selection keeps a rewrite only where neither compiler counts more
  instructions after it: 238 kept, 13 dropped, no loss left.
- Instruction count is a proxy; cycles were not measured.

**Four soundness faults fixed.** A code review of the merged PR 4 found
four ways the front ends or the lifting could make a false match; each
was reproduced, fixed, and is now a regression test that fails on the
old code (`exact/test_review.py`, run first by `run_exact.sh`):

1. A loop nested in another's first iteration got the same id as its
   parent, so a call to one could be read as the other. Ids now come from
   one counter taken before the body is read.
2. A loop body that can stop or return part way (`break`, an early
   return) was emitted as a complete iteration. Such a loop is now no
   unit, and its values are opaque.
3. A loop match proved only under a restriction (32-bit inputs, a
   precondition, input bytes) was lifted into function matching as if it
   held everywhere. Only unconditional matches are lifted now.
4. C operands of different signedness were compared without the usual
   arithmetic conversions (`-1 < 1U` read as true). Both operands are now
   converted to the common type first.

A bot review of PR 6 then found a fifth: the check that an array
schedule's loop counter steps by exactly one was dead code, so a loop
stepping by two, or moving its counter twice, could be read as a
schedule. The counter must now be moved once, by one, as the body's last
statement (test `counter_step`, which fails on the old code). The 21
schedules found on the whole corpus are the same before and after the
fix, so the results below stand. The same review asked that the
optional unit cache (`UNITS_CACHE`) not load a pickle anyone else could
have written; the cache has since been removed altogether.

A second bot review found three more, each now a regression test that
fails on the old code and passes on the new:

6. A Python conditional whose condition can exceed 64 bits was handed to
   the solver as its low 64 bits, which can be zero when the integer is
   not (`pyite_truth`: the old checker proved a false equality). The
   shortcut now applies only when the condition's range stays within 64
   bits; otherwise the exact integer encoding is used.
7. A loop turned into an array schedule no longer recorded that it
   writes the array, so a later read of that array in the function could
   be taken as the untouched input (`store_after_schedule`: the old code
   matched a function that writes `A[0] = 9` first with one that does
   not). The loop's writes are now recorded whatever form its body takes.
8. Two nested Python loops over one sequence shared one counter
   (`nested_sequence`). Each lowered loop now gets its own counter, under
   a name no Python identifier can take; a `for` loop whose body rebinds
   its counter, its bound or its sequence is not lowered at all.

The whole corpus was re-run with all eight fixes: the same 188 matches
(only the internal counter names differ), the same 303 rewrites and the
same compiler counts. Two synthesis candidates the solver used to refute
are now left undecided, and are not used.

**Re-run on the whole corpus with the fixes.**

| Run | Matches | Across languages | Proof per component | Concrete re-check | Time |
|---|---|---|---|---|---|
| loops and functions | 188 (8 whole loops, 67 step, 113 functions; 8 under a precondition) | 62 (was 52) | 205 normal form, 57 solver | 0 disagree | 951 s |
| synthesis | 303 of 1,258 components rewritten; 18,299 to 14,319 cycles | | 1,082 candidates, 231 refuted by proof, 26 undecided and not used | 0 disagree | 1,600 s |

New across languages: the Python CRC references of crc16 and crc32 join
the Idol loops, and the SHA-1 round loop joins C. Fix 3 removed the
lifting of restricted loop matches (no loop result atoms are lifted in
this run), so a function match that rested on one is no longer claimed.

## Previous round: tables, unrolled loops, all of C, and code nobody wrote

Four additions, each gated, each with its proof obligation stated.

**Constant tables are functions of their index** (`exact/tables.py`).
A small concrete interpreter of the statement language runs each Idol
file's top-level table definitions (`tab = build()`). For every table
the matcher then looks, across Idol, C and Python, for a unit whose
value has one free input and reproduces the whole table, checking every
index (a proof, not a sample; `../proof/Tables.lean`, `checkall`,
`tableread`). A read `tab[e]` whose index the range analysis puts inside
the table becomes that function of `e`. crc32's and crc32c's tables are
reproduced by their own `build` loops, and C md5's `S` by Idol's `shift`;
sha3's five tables, crc32's slice table and md5's `K` have no generator in
the corpus and stay inputs. Tables under 8 entries are not searched: too
many functions fit them by chance.

**Constant-bound loops unroll** (`exact/units.py`, `unroll`). A loop
whose guard constants decide at every step (`for k = 0 while k < 8`) is
its body written out, so an eight-step bit loop is a term of its inputs,
not an atom, and a helper holding such a loop can be inlined. A select
`c ? (x ^ k) : x` becomes `x ^ (k & -c)`, so each unrolled step names
`x` once and eight steps stay small. Never inlined: a helper whose loop
would stay an atom, since that atom would name no unit.

**Matches under a stated precondition** (`exact/loops.py`, `verify`).
When a component fails on all 64-bit inputs, the 64-bit inputs it reads
are tried once more below 2^63 (top bit clear). The match is kept only if
every restricted state variable stays below 2^63 after a step, so the
precondition is an invariant; it is reported with the match. This is
`stepcongr` with `D` the precondition (`Tables.lean`, `condcongr`).

**Loops matched on the iterations they make** (`exact/loops.py`,
`verify_guarded`). A counter that starts at a constant, steps by one and
is guarded by `i < N` stays in `[start, N]`; C constant arrays
(`static const` with an initializer) get the same generator search as
Idol tables, and a read whose index the range analysis cannot place is
rewritten with its range kept as a side condition. Two loops then match
on the iterations they actually make: assuming both sides' counter
ranges and both guards, every side condition must follow, each matched
component must be equal, the ranges must hold again after the step, and
for a run match the guards must agree on the ranges. That is
`guardcongr` in `Tables.lean`.

Together they close the gap the last round listed:

- **MD5, whole loop.** Idol's round loop (`md5.id`, `digest`) and the C
  realization's (`realize.c`, `block`) are one whole loop: all four state
  words and the counter, guard included. C reads its shift amounts from
  the constant table `S[64]`; Idol computes them in `shift`. The generator
  search finds that Idol's `shift` reproduces all 64 entries of C's `S`,
  so the C read becomes Idol's function, and the match holds on every
  iteration either loop makes (counter in `[0, 64]`, under the guards).
  The constants `K` and `ks` still line up as reads, as SHA-256's did.

- **CRC-32, table against bits.** Idol's table-driven byte loop
  (`crc32.id`, `narrow`, and the tail of `broad`) and the C realization's
  bit-by-bit loop (`realize.c`, `narrow`, eight shifts per byte) are one
  whole loop step, both state variables, for CRC states below 2^63. Below
  that bound the two are equal for every byte; above it they differ in
  fact (Idol divides with sign, C shifts unsigned), so the precondition is
  the true one, not a gap in the prover.

**All of C, almost.** The C front end now declares the type names system
headers would have supplied (`z_off_t`, `XXH64_hash_t`, `Display`, ...)
from where the parser stops, and expands varargs and printf width macros.
101 of 102 C files are read (was 79); the one left is an X11 test stub.

**Code nobody wrote** (`exact/synth.py`). For every subterm of every
Idol and C unit, every term of at most 3 operators over the subterm's own
inputs and constants is enumerated bottom up, one per behaviour on 64
fixed samples, with each operator costed by its latency (divide and
remainder 20, multiply 3, the rest 1). A subterm matching a cheaper term
is a candidate; it counts only once the normal form or the solver proves
it equal on every input (for C, on every value of each variable's type).
Rewrites compose bottom up, and each rewritten component is proved again
whole and checked on random points.

| Corpus | Components | Rewritten | Cycles | Operators | Candidates | Refuted by proof | Disagree | Time |
|---|---|---|---|---|---|---|---|---|
| Idol and C units, all four repositories | 1,287 | 301 | 18,244 to 14,256 (22% less) | 4,739 to 4,073 | 1,083 | 235 | 0 | 1,301 s |

What the savings are, honestly:

- **Idol: 154 components, 3,246 cycles, 23 operators.** Almost all of it
  is strength reduction: Idol writes every mask and shift as `%`, `//`
  and `*` by powers of two, and under Idol's floor semantics `x % 2^k`
  is `x & (2^k - 1)` and `x // 2^k` is `x >> k` for every signed input.
  A compiler that knows those semantics makes the same change, so this is
  what Idol's own compiler should do, proved, not a speedup over one that
  already does. Beyond that: SHA-256's majority `(a & b) ^ (a & c)` is
  `a & (b ^ c)`, and adler32's unrolled body has a one-operator cheaper
  form. Some of the rest is on terms the unrolling itself makes (a first
  iteration that starts from 0).
- **C: 147 components, 713 cycles, 650 operators.** Nearly all are masks
  that the C front end inserts to model unsigned widths and that the C
  type already guarantees. A C compiler removes those too. They make the
  model smaller for the solver, not the program faster.
- **235 candidates were refuted** by the proof after agreeing on all 64
  samples, so sampling alone would have made wrong rewrites; none reached
  the counted results.

**Re-run on the whole corpus.**

| Run | Units read | Matches | Across languages | Proof per component | Concrete re-check | Time |
|---|---|---|---|---|---|---|
| idol-lib, idol-eyes, software, software-redundant-compute-expands | 593 functions, 574 loops (305 Idol, 101 of 102 C, 552 Python files) | 172 (7 whole loops, 57 step, 108 functions; 3 under a precondition) | 52 (was 19) | 184 normal form, 45 solver | 0 of 172 disagree | 211 s |

New across languages, beyond CRC-32: Idol's 32-bit big- and
little-endian word loaders in chacha, md5, qoi, sha1, sha256, snappy and
xxh32 equal qoi's C `be32` under a reordering of the four byte reads, and
the byte-accumulating loops of Idol's cbor, msgpack and protobuf decoders
equal the 64-bit loaders in blake2b's and xxhash's C on the accumulator.

**Five old matches are gone, on purpose.** Two Idol functions in
different files that call their own helper of the same name (`hash`,
`push`) were treated as calling one function. A call to a function the
file defines now names that definition by its text, so identical
definitions still meet and different ones do not; that drops
`murmur3.text = xxh32.text` and `flatbuf.put32 = md5.emit`. The other
three paired crc32 with crc32c structurally, with each table as an
input; with the tables now known, the two polynomials differ, so they
are not equal.

The normal form now refuses a term whose atom keys would explode (the
unrolled CRC terms), leaving it to the solver instead of exhausting
memory.

Then out of reach, closed in the round above: SHA-1's Idol round loop
extends its message schedule in place, and Python's CRC reference
iterates bytes without a type.

## Previous answer: whole loops and whole functions, across Idol, C and Python

The graph no longer stops at straight-line blocks or at matching names.
Three front ends (`exact/units.py`) read Idol, C and Python into one
statement language and one symbolic executor: ifs merge into selects,
small pure helpers are inlined (Idol's `turn`, C's `static` functions,
Python helpers, early-return chains included), every loop becomes a unit
whose components are the next value of each variable it assigns, and
after the loop each variable is an atom over the loop's inputs, so the
enclosing function stays one term. C is read under its types: unsigned
values are masked after every operator that can leave their width,
`int` is read as signed 32-bit, signed arithmetic is the mathematical
one (exact for every execution C defines). Array reads become read
inputs, so a loop that indexes from 1 can match one that indexes from 0.

`exact/loops.py` then matches units by behaviour, not names. A match is
a renaming of one unit's inputs onto the other's plus a domain for each
input (the C type, or one uniform width when neither side is typed),
under which the matched components are equal, decided exactly by the
normal form or the solver. For loops it is either a step match (a set
of state variables closed on both sides whose next values agree) or a
run match (the guards agree too, so the whole loop agrees, whatever the
trip count). `../proof/Loops.lean` proves both, with projections
(`stepcongr`, `runcongr`, `projcongr`, `matchcongr`, no axioms).

| Run | Units read | Matches | Across languages | Proof per component | Concrete re-check | Time |
|---|---|---|---|---|---|---|
| idol-lib, idol-eyes, software (C), plus four repos' Python | 596 functions, 528 loops (305 Idol, 79 of 102 C, 550 Python files) | 138 (6 whole loops, 41 step, 91 functions) | 19 | 168 normal form, 22 solver | 0 of 138 disagree | 218 s |

What it found across languages:

- **SHA-256.** Idol's compression loop (`sha256.id`, `digest`) and the C
  realization's (`realize.c`, `block`) are one whole loop: all nine
  state words and the counter, guard included, with `q` playing `hh`,
  `j` playing `i`, and the reads `ks[j + 1]`, `w[j + 1]` lining up with
  `K[i]`, `w[i]` (the 1-based and 0-based layouts, stated with the
  match). All nine components close by the normal form; the guard by the
  solver.
- **Rotations.** Idol's 32-bit rotations in chacha, md5, murmur3, sha1
  and xxh32 equal the C rotations in md5's `realize.c`, murmur3's and
  xxh32's `bench.c` on 32-bit values, whatever each side calls its
  arguments.
- **adler32 combine.** Idol's `combine` (three copies, two of them in
  the redundant atlas) equals Python's reference `combine` as a whole
  function.

Within one language it found the same loop twice in different homes
(cbor and msgpack, json and toml, three byte-loaders in blake2b and
xxhash); 86 of the 138 matches are within Idol.

To get the SHA-256 match the normal form had to grow twice:
`and` now uses the known width of an operand (one side below 2^w means
each side counts only modulo 2^w), and nested low-bit atoms are
expanded all the way down. Both are covered by the fuzz gates.

**Rewrites.** `exact/extract.py` costs every member of every proven
class by its operators with shared subterms counted once, and rewrites
every source site to the cheapest member. On these repositories that
removes only 8 operators at 4 sites (leb128's signed encoder recomputes
a remainder it already has, and adler32's unrolled body has a one-op
cheaper equal form). Most proven classes are already at their cheapest,
and the pairs of loops and functions matched within one language cost
the same on both sides.

The one pass over today's idol-lib also grew: 18 equal pairs instead of
16, 0 solver calls, 0.26 s. The two new ones are new code: cbor and half
decode a half-float's sign and exponent the same way, one with division
and remainder, the other with shifts. The arrival index took that commit
in 8 ms and still ends with exactly the one pass's classes.

What does not match yet, and why: md5 and sha1 rounds compute their
shift and choice from the round number in Idol and read them from a
table in C; crc32 in Idol reads a table where C calls a bitwise
function. Those are equal only on the table's contents, which the
matcher treats as inputs. 23 of the 102 C files use types or syntax the
C front end does not read.

## One graph across Idol and Python, joined on arrival (previous answer)

The one pass now reads Python as well as Idol and puts both on the same
graph. Every Python function in idol-lib, idol-eyes, software and
software-redundant-compute-expands is executed symbolically
(`exact/pyfront.py`: assignments, augmented assignments, `if` merged
into a select, expressions over integers), and its terms are read under
the 64-bit observer: Python computes over the integers, the observer
keeps the low 64 bits. Idol and Python terms then go through the same
fingerprints, the same normal form and the same solver.

| Run | Terms | Pairs | Equal pairs | Across both languages | Undecided | Solver calls | Time | Memory |
|---|---|---|---|---|---|---|---|---|
| Idol and Python, one pass | 689 (495 Idol, 194 Python) | 237,016 | 24 | 8 classes | 0 | 0 | 1.9 s | 24 MB |

The eight classes that span both languages are the Idol code and the
Python reference model that was written to check it: adler32's
combine (both halves, all four limbs), murmur3's seed, snappy's and
the decoders' position step. Before this round six of them were left
undecided, because Z3 times out when a problem mixes integers and
bit-vectors. Two additions settle them with no solver:

1. **Range analysis.** Each subterm gets an integer interval. When
   every subterm of a Python term stays within 64 bits, its integer
   value is its 64-bit value, so Python's floor division, remainder
   and right shift by a positive constant are Idol's. Ring and bitwise
   operators commute with taking the low 64 bits at any size.
2. **Modular keys.** `x % m` for any constant `m > 0`, with `x` in
   range, is keyed by the integer polynomial of `x` with every
   coefficient reduced mod `m`. That is what makes Idol's `+ 65520`
   and Python's `- 1` inside `% 65521` the same.

Both are proved in Lean (`../proof/Modular.lean`: `modreduce`,
`modkey`, `inrange`, `idoldiv`, core Lean only) and fuzzed: 13,992
pairs the rules call equal, 0 disagree on edge and random inputs
(`exact/fuzz_mod.py`). As an independent audit the solver, now given
in-range Python as bit-vectors, confirms 21 of the 22 cross-language
joins and refutes none; it times out at 60 s on adler32's `b` limb,
the one with a product inside `% 65521`.

**Arrival.** `exact/index.py` keeps the graph as one append-only
JSON-lines file: each new term is a line with its fingerprint and key,
each join a line naming its two witnesses and how they were decided,
and nothing written is edited. A term's fingerprint depends only on
its own variables, so it stays valid for every later arrival. Replaying
idol-lib's history through it (one commit in forty, then HEAD, then
the Python roots):

| Arrival | New terms | Joins | Time to index |
|---|---|---|---|
| 63ee928 | 212 | 4 | 0.12 s |
| 5f610ae | 44 | 1 | 0.03 s |
| 7825cd0 | 70 | 0 | 0.03 s |
| 477a2a6 | 51 | 2 (both onto older terms) | 0.04 s |
| bf391fc | 113 | 7 (5 onto older terms) | 0.06 s |
| f203d0f (HEAD) | 17 | 0 | 0.009 s |
| Python roots | 194 | 8 (all onto Idol terms) | 0.05 s |

The index ends with exactly the classes of the one pass over HEAD, and
`index.py check` re-derives every line (fingerprints, keys, joins).
New code costs only its own terms: the last Idol arrival took under
10 ms, against 0.24 s for a fresh pass over the whole library.

## One pass over idol-lib, at the finest grain (previous answer)

The engine no longer checks obligations one pair at a time. It takes
every distinct term in the library (495 terms from 1,035 sites across
140 files of idol-lib), and decides all 122,265 pairs among them in one
pass, at the finest grain: every 64-bit input to every variable and
every callee behind every call and index read.

1. **Fingerprint.** Each term is evaluated once on the resolved
   points. Terms with different fingerprints differ (one point tells
   them apart), and a fingerprint read off the meaning never separates
   equal terms (`bucketcomplete`, `onepass`), so only terms that share
   a bucket can be equal and none is missed.
2. **Exact normal form** (`exact/nf.py`), inside buckets. Polynomials
   over Z/2^64 go to the falling-factorial canonical form of
   polynomial functions mod 2^64 (two polynomials are the same
   function exactly when these agree). Or and xor are rewritten
   exactly into and. Low bits and right shifts by constants form a
   modular tower: `x % 2^k` is keyed by x's canonical form mod 2^k,
   `x // 2^k` by `x - low_k(x)`. Calls and index reads are atoms keyed
   by their arguments' forms (exact for any callee). Equal keys are
   equal functions (`keysound`); the fuzz gate checks this against Z3.
3. **Solver** (Z3, bit-vectors with uninterpreted functions) only for
   pairs in a bucket whose keys differ. A counterexample goes on an
   append-only ledger and re-splits the bucket (`ledgermono`).

| Engine | Pairs decided | Equal pairs found | Time | Memory |
|---|---|---|---|---|
| One pass (fingerprint, normal form, solver) | 122,265 | 16 | 0.17 s | 14 MB |
| One pass without the normal form | 122,265 | 16 (14 solver calls) | 0.25 s | 61 MB |
| Every pair on its own, then the solver | 122,265 | 16 | 1.14 s | 61 MB |
| egg, all terms in one e-graph, 10k nodes | 13 | 13 | 0.03 s | 6 MB |
| egg, 2.2M nodes | 14 | 14 | 33.4 s | 774 MB |
| Z3 alone on every pair | estimated ~6,600 s from its measured rate | | | |

The one pass needed no solver call on this library: the normal form
settled every equality, including leb128's `(v - ((v % 128 + 128) %
128)) // 128 = v // 128`. Every equality it reports is confirmed by
the solver afterwards (gate, not timed), and it holds every equality
egg finds at all three limits. egg's small run is faster and smaller,
but it finds 13 of the 16 and says nothing about the other 122,249
pairs.

Run per obligation, the same stages (`exact/xdecide.py`, now with the
normal form) decide the 1,415 within-file rows in 0.03 s and 13 MB and
the 2,575 cross-component rows in 0.06 s and 14 MB, against Z3 alone
(93 s and 368 MB, 139 s and 628 MB, each leaving 3 to 4 rows undecided;
the timeout count varies with machine load) and egg (2.0 s and 20 MB,
3.8 s and 19 MB, deciding only the equal rows).

Where it still loses: the in-process Rust engines use about 3 MB
against the Python pass's 13 to 14 MB, but none of them is exact at
this grain. On the suites, the 3 planted rare-difference rows need the
solver (about a second each), so egg is faster there and Z3 alone is
slightly smaller.

## Finest grain, per obligation (previous answer)

The figures in this section are from before the normal-form stage was
added; the current per-obligation figures are in the section above.

At the finest grain the bound allows, every 64-bit input to every
variable and every possible callee for every index read and call, the
composed exact decider (`exact/xdecide.py`) is the only engine here
that decides every row exactly with no false join, on all three
corpora: real code within files, real code across files and
components, and the mechanism suites.

It runs four stages, cheapest first, each sound: hash-consed
identity, refutation on 64 resolved points, refutation on a ledger of
every counterexample learned so far (append only), then an exact
decision by Z3 over bit-vectors with uninterpreted functions on the
rows that survive. A counterexample from the solver goes on the
ledger.

| Corpus | Rows | Composed exact | Z3 alone | egg | 64-point decider | Witness search |
|---|---|---|---|---|---|---|
| Real, within files | 1,415 | 1,415 decided, 0.10 s, 65 MB | 1,408, 126 s, 271 MB | 10, 2.6 s, 20 MB | 1,415, 0.04 s, 2.9 MB | 1,414, 0.07 s, 3.2 MB |
| Real, across components | 2,575 | 2,575, 0.12 s, 58 MB | 2,570, 152 s, 359 MB | 9, 4.9 s, 19 MB | 2,575, 0.09 s, 2.9 MB | 2,575, 0.09 s, 3.1 MB |
| Mechanism suites | 41 | 41, 2.5 s, 144 MB | 41, 11.8 s, 165 MB | 32, 0.19 s, 40 MB | 38, 3 false joins | 35, 0.21 s, 3.3 MB |

"Decided" counts rows whose verdict matches the finest-grain truth.
The truth is the composed decider's verdict, and Z3 alone never
disagrees with it where both decide (gate). egg and the rewriting
engines can only prove equalities, so they leave every unequal row
undecided.

Where it stands against the state of the art:

- **Against Z3 alone:** better on every axis. It decides the rows Z3
  times out on (7 real, 5 cross), about 1,000 times faster, in a
  quarter of the memory.
- **Against egg:** decides every row where egg decides 9 to 32, and is
  faster on real code. It loses on memory (Z3's library is about
  55 MB resident) and on the suites' time (the solver spends about a
  second on each planted rare row).
- **Against the 64-point decider and the in-process Rust engines:**
  slower and larger, because of the solver. But the 64-point decider
  joins all 3 planted rare-difference rows, which are unequal at the
  finest grain, and the rest leave rows undecided.

So it is on the frontier with the best correctness of any engine and
the best time and memory of any exact engine, and it does not
dominate on time and memory. The open directions for that are in
`/mnt/project-files/equivalence-generalization/vectors.md`: an exact
normal form for ring and bit operators to drop the solver on most
rows, and learning rewrite rules from exact equalities.

The earlier section, inside the 64-point bound, follows unchanged
below; at that grain the 64-point decider beat every engine, and the
planted rare rows show why that grain is too coarse.

### Inside the 64-point bound (previous answer)

Inside the bound, the bounded decider (`--engine decide`) beats every
other engine here: on every suite it finds every join any engine finds,
and it uses no more operations, time or memory than any of them (37 of
37 comparisons in the latest run, gate `decider at least as good as
every engine`; at this grain its 3 false joins on the planted rare
rows count as joins).

It is the simplest possible procedure for this job. Both terms go into
one hash-consed DAG, identical roots join with no work, and otherwise
every resolved point is evaluated bottom-up, with the shared subterms
evaluated once, stopping at the first point that differs.

What holds by construction, and what is only measured:

- **Joins, proved.** It joins `o(a)` and `o(b)` exactly when they agree
  on every resolved point (`boundedexact`). Any engine sound for a
  meaning the observer reads can only state joins it already holds,
  whether of observed terms (`decidermax`) or of raw terms
  (`decidercovers`). So no sound procedure finds a join it misses.
- **Allocation, by construction.** It allocates no rewrite nodes.
- **Operations against the witness search and saturation with
  falsification, by construction.** Both start with the same
  early-exit evaluation loop on the same points; the decider stops
  there, and its shared DAG never evaluates more nodes than the tree.
- **Operations against plain greedy and plain saturation, measured.**
  These use no evaluations, so the margin is not structural. The
  closest is greedy with the generative rule: 6,784 against 7,571
  operations.
- **Time and memory, measured.** Margins on the small suites are a few
  milliseconds and mostly process startup.

What it gives up: its joins are of observed terms at the resolved
points. A join of raw terms that must survive widening the bound still
needs a rewriting derivation, and those engines stay available for that.
Its cost grows with points times DAG size, so a bound with far more
points than the 64 here is unmeasured.

The earlier comparison (no single procedure dominant) was among the
rewriting engines and the plain evaluator; the decider replaces the
plain evaluator and moves the frontier to one point.

Every procedure here only appends joins on witnesses, so the graph
stays sound and grows monotonically whatever the search does, and the
partition does not depend on the order witnesses arrive (`soundiff`,
`joinssound`, `orderfree`, with `Ops.joingrows`).

## Proved (`../proof/Saturation.lean`, on the canonical `Core` and `Ops`)

| Theorem | Statement |
|---|---|
| `soundiff` | A valid graph is sound for a meaning exactly when every join entry is: heuristics, beams, schedules and fuel cannot affect soundness |
| `joinsound`, `joinssound` | Any run of joins on equal-meaning witnesses keeps the graph valid and sound |
| `orderfree` | Same join entries up to membership, same equivalences: arrival order changes what a bounded search finds, never what the graph says given the same witnesses |
| `appliedsound` | Joins of observer-applied terms never leak across observers |
| `boundedexact` | With every agreeing pair joined, `o(a)` and `o(b)` stand together exactly when their keys agree: exhaustive evaluation is complete and sound inside the bound |
| `saturationmax` | Every equivalence a search states from rule instances the saturated graph holds stands in the saturated graph |
| `fuelbound` | Steps costing at least one unit, paid from a budget plus capped refunds, number at most budget plus cap: the dividend cannot make a search run forever |
| `sumperm` | Reordering operands never changes a sum: AC sorting is a sound witness |
| `decidermax`, `decidercovers` | Whatever a sound engine joins, of observed or raw terms, the bounded decider joins at every observer that reads the meaning |
| `refutesound`, `refutedne` | A point that tells two sides apart rules out any sound join of them |
| `ledgermono` | Appending counterexamples to the ledger never takes a refutation back |
| `bucketcomplete`, `onepass` | Deciding only pairs that share a fingerprint finds every equal pair |
| `keysound` | A normal form whose keys mean what the terms mean joins only equal terms |

The falling-factorial canonical form itself is not proved in Lean; it
is a published result, and the fuzz gate checks every equality the
normal form claims against the solver.

`../proof/Modular.lean` adds the modular and in-range rules:

| Theorem | Statement |
|---|---|
| `modreduce`, `modkey` | A polynomial's remainder mod `m` is unchanged by reducing its coefficients mod `m`, so equal reduced coefficients give equal remainders whatever the atoms are |
| `inrange` | An integer within 64 bits is its own low 64 bits read as signed, so Idol and Python compute the same number for it |
| `idoldiv` | Idol's division by a positive constant (remainder first) is floor division, Python's |

`../proof/Loops.lean` adds whole loops:

| Theorem | Statement |
|---|---|
| `stepcongr` | Bodies that commute through a map on a set the first body keeps agree after any common number of iterations |
| `runcongr` | If the guards also agree through the map, the loops run while their guards hold agree, with any fuel |
| `projcongr`, `matchcongr` | The same for projections: matched parts that evolve on their own match as loops |

`../proof/Tables.lean` adds tables and preconditions:

| Theorem | Statement |
|---|---|
| `checkall`, `tableread` | Checking a table against a function at every index below its length makes every read below that length equal to the function |
| `condcongr` | A loop match under a precondition that each step keeps is a match on every run that starts inside it |
| `guardcongr` | A run match needs the invariant kept, and the bodies to commute, only on steps the guard allows, with the guards agreeing on the invariant |

`../proof/Arrays.lean` adds arrays a loop rewrites:

| Theorem | Statement |
|---|---|
| `slotne` | Two indices less than `L` apart sit in different slots mod `L` |
| `ringwindow` | If every slot holds the entry of the last `L` indices that maps to it, storing entry `j` in slot `j % L` keeps that true one step later |
| `ringread`, `ringnow` | Under that window, slot `(j - d) % L` holds entry `j - d` for `1 <= d <= L`, and after the store slot `j % L` holds entry `j` |

All 39 use at most propext and Quot.sound; the thesis gate passes. The
key in `boundedexact` and `decidermax` is any observer, so they hold
for the finest-grain key (every input, every callee) as well as for
64 points.

## Measured

Corpus: 1,415 obligations harvested from 140 Idol source files in
idol-lib (pin in `results/pins.txt`) by symbolic execution of
straight-line blocks and of loop bodies unrolled 1, 2 and 4 times
(`harvest.py`). 12 agree on the 64 witness points; 1,403 are refuted
by them. The agreeing ones include adler32's four-way unrolled block
against four iterations of its tail loop. Plus targeted suites for
each mechanism (`suites.py`, 38 rows), which are tests written for
the mechanism, not samples of real code.

Same contract for every engine: same rows, same rules (including the
AC and linear macros), same witness points, same fuel ceiling (the
baselines get the witness search's budget plus its dividend cap).

### Real code (1,415 rows)

One shared cost unit for every engine: node evaluations plus rewrite
match steps plus rewrite allocations (the independent audit on fresh
points is not counted).

| Engine | joins | operations | time | peak memory |
|---|---|---|---|---|
| Bounded decider | 12 | 24,585 | 0.037 s | 2.9 MB |
| Plain evaluation (no sharing) | 12 | 42,606 | 0.037 s | 3.0 MB |
| Saturation + witness falsification | 11 | 43,889 | 0.050 s | 3.3 MB |
| Witness-guided search | 11 | 55,995 | 0.077 s | 3.2 MB |
| Plain greedy + backoff | 3 | 2,819,850 | 5.46 s | 3.6 MB |
| Saturation, same budget | 11 | 3,168,215 | 2.91 s | 9.8 MB |
| Saturation to the bound (100k nodes) | 11 | 320,126,465 | 127.8 s | 2.5 GB |

The 12th real join (leb128: `v // 128` against an expression with
`%` and `//`) needs division rules the rule set does not have, so no
rewriting engine finds it; the decider joins it because the two sides
agree on every resolved point.

### Mechanism suites (38 rows; the 3 rare rows are in the finest-grain table)

| Suite | decider | witness | greedy | saturate (budget) | saturate (bound) |
|---|---|---|---|---|---|
| AC sums and products, 6 to 20 operands | 8/8 | 8/8 | 0/8 | 8/8 | 8/8 |
| Factoring join explosion | 8/8 | 5/8 | 5/8 | 6/8 | 8/8 |
| Valleys (must pass a larger term) | 6/6 | 6/6 | 5/6 | 6/6 | 6/6 |
| Meet in the middle | 3/3 | 3/3 | 1/3 | 3/3 | 3/3 |
| Refuted near-misses pruned | 5/5 | 5/5 | 0/5 | 0/5 | 0/5 |

Operations over all 38 rows: decider 41,316, witness 92,475, greedy
90,735, saturation to the bound 200,780.

With the generative rule `a -> (a+1)-1` switched on, plain greedy
proves 13 of 14 on the generative, cycle and valley rows against the
witness search's 10: the search loses valleys when the generative
rule competes for its beam. The decider joins 14 of 14 with 6,784
operations against greedy's 7,571; it uses no rules, so the generative
rule cannot slow it.

### Divergence mechanisms

| Mechanism | Without the fix | With it |
|---|---|---|
| Generative rule | saturation reaches a fixpoint on 0/5 rows, 39,435 nodes (5/5 and 142 nodes without the rule) | witness search stays inside budget plus cap on every row (max 90 nodes) |
| AC blowup | saturation without AC recognition: 6/8, 64,139 nodes | witness search: 8/8, 434 nodes |
| Join explosion | witness search 5/8 at 13,373 match steps | saturation to the bound 8/8 at 76,668: here the search is cheaper and saturation is stronger |
| Cycles | naive provenance (every re-derivation kept): cyclic on 8 of 14 rows, 4,000,064 walk steps, 3,999,958 double credits | first-parent-min-depth: acyclic on 14/14, 135 walk steps, 0 double credits |

In a hash-consed e-graph, wrapping and peeling rules on a cycle such
as `x = f(x)` saturate by themselves; the danger shows up in walks
over terms and derivations, which is what the cycle gate tests.

### Components (each switched off, everything else on)

| Component | Suite | joins on / off | fuel on / off | verdict |
|---|---|---|---|---|
| Hard behavioral falsification | real | 11 / 0 | 3,167 / 3,449,385 | helps (it also steers anti-unification) |
| Anti-unification focus | real | 11 / 11 | 3,167 / 4,890 | helps (fuel) |
| AC multiset recognition | AC | 8 / 4 | 475 / 16,475 | helps |
| Linear-form recognition (added, not in the design) | real | 11 / 10 | 3,167 / 8,679 | helps |
| Bidirectional cones | real | 11 / 3 | 3,167 / 10,493 | helps |
| Bridge quota (80/20 beam) | valleys | 6 / 1 | 5,970 / 20,203 | helps |
| Provenance credit + UCB1 | all suites | 30 / 29 | 21,390 / 25,165 | helps, slightly |
| Merge dividend | all suites | 30 / 30 | 21,390 / 21,204 | no benefit measured |
| Depth fuel | all suites | 30 / 30 | same | no effect measured |
| Entropy tiebreak | all suites | 30 / 31 | 21,390 / 18,237 | hurts |

Provenance: 16-byte `ProvNode` (checked at startup), per-epoch arena,
BASE sentinel, overflow slab for three-premise rules, first parent
wins unless strictly shallower, deepest-first walk with decay 0.85,
bridge bonus 1.5, collision bonus 2, flushed into the rule table at
epoch end. Largest arena seen: 1,976 bytes. Credit reached inner bridge
rules through congruence (171.9 units). Overhead with identical
decisions, median of 5 runs over the real corpus: 32.0 ms with
provenance against 32.3 ms without in the latest run (25.5 against 25.0
in the first), so the overhead is within run-to-run noise.

## Not established

- The suites are written for their mechanisms; the real corpus is
  idol-lib's Idol plus the Python of four repositories. Other
  languages are not read yet.
- The Python front end covers straight-line integer code with `if`;
  loops, floats, strings, containers and exceptions stop a function's
  harvest at that point. Division by zero, which raises in Python, is
  modelled as one fixed value of its dividend.
- One cross-language join (adler32's `b` limb) rests on the normal
  form and its Lean proof and fuzzing alone; the solver times out on
  it.
- Witness rows are property-test points generated per row, not
  recorded executions or release diffs.
- Real joins are straight-line arithmetic only: the harvester skips
  branches, stores, strings and calls with side effects.
- The decider's wins on the small suites are a few milliseconds and
  mostly process startup; each configuration was timed once.
- The estate's existing equivalence witnesses are spelling-level (the
  registry joins byte-identical texts); on these obligations they find
  0 of 12 by construction. idol-lib's redundant campaign has no
  expression-equivalence procedure to run here, so it is not compared.
- The dividend and depth fuel showed no benefit on these suites, and
  the entropy tiebreak made results worse. They stay in the code
  because they were specified, with their measured effect stated.
- Rust and Python mirror the Lean definitions by reading, not proof.

## Reproduce

```
IDOL_LIB=/path/to/idol-lib sh run.sh         # builds wsat (std only), harvests, runs everything, gates
IDOL_LIB=/path/to/idol-lib PY_ROOTS="/path/a /path/b" sh exact/run_exact.sh
                                             # finest grain, across languages, arrival replay: needs z3-solver and egg 0.9.5
python3 gate.py results                      # gates over the committed results
python3 exact/gate_exact.py results          # finest-grain gates
```
