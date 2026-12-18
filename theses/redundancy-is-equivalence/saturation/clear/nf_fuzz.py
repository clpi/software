"""Random pairs near the 64-bit edge, and Python terms, Idol against Python.

The recorded pairs rarely take a modulus near 2^63, so this draws 1,500
pairs (% e m) with m up to 2^63 - 1 and constants at the overflow edges
(2^62, 2^63 - 1, -2^63, 3037000500, ...), half of them value-preserving
variants of each other, and requires clear/nf.id's verdict to equal
exact/nf.py's on every pair both decide (recorded pairs and each source
paired with the next target, as clear/nf.id reads them). It found Codex's
PR 15 finding: before addmod, 13 of 3,000 verdicts were wrong. A second
1,500 pairs are Python terms (py t): integer semantics read modulo 2^64,
constants past 64 bits, and the operators that see the whole integer
(//, %, >>, comparisons, conditionals), which clear/nf.id keys by exact
integer polynomials with big coefficients.

    python3 clear/nf_fuzz.py IDOL OUT.json
"""
import json
import os
import random
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "exact"))
from bv import parse  # noqa: E402
from nf import nfkey  # noqa: E402
from sem import ev  # noqa: E402

SEED = 20261218
C = [0, 1, 2, -1, -2, -3, 3037000499, 3037000500, -3037000500, 2**62, -(2**62),
     2**63 - 1, -(2**63), 2**63 - 2, 4611686018427387905]
M = [2**63 - 1, 2**63 - 25, 2**62 + 1, 3037000501, 1000000007, 7, 2**61 - 1]


def pairs():
    R = random.Random(SEED)

    def leaf():
        return R.choice(["x", "y", str(R.choice(C)), str(R.randint(-50, 50))])

    def expr(d):
        if d == 0 or R.random() < .3:
            return leaf()
        op = R.choice(["+", "-", "*", "neg"])
        if op == "neg":
            return f"(neg {expr(d - 1)})"
        return f"({op} {expr(d - 1)} {expr(d - 1)})"

    def variant(e):
        k = R.choice(C)
        return R.choice([f"(- (+ {e} {k}) {k})", f"(+ 0 {e})", f"(* 1 {e})", f"(neg (neg {e}))"])

    out = []
    for _ in range(1500):
        m = R.choice(M)
        e = expr(R.randint(1, 4))
        b = variant(e) if R.random() < .5 else expr(R.randint(1, 4))
        out.append((f"(% {e} {m})", f"(% {b} {m})"))

    # Python terms: integer semantics read modulo 2^64, constants past 64
    # bits, and the operators that see the whole integer
    PC = C + [2**64, 2**70 + 3, -(2**80), 10**25]

    def pleaf():
        return R.choice(["x", "y", str(R.choice(PC)), str(R.randint(-9, 9))])

    def pexpr(d):
        if d == 0 or R.random() < .3:
            return pleaf()
        op = R.choice(["+", "-", "*", "neg", "~", "&", "|", "^", "py//", "py%", "py>>", "py<<",
                       "pycmp<", "pycmp==", "pyite"])
        if op in ("neg", "~"):
            return f"({op} {pexpr(d - 1)})"
        if op in ("py//", "py%"):
            return f"({op} {pexpr(d - 1)} {R.choice([2, 3, 8, 7, 2**40, 2**64])})"
        if op in ("py>>", "py<<"):
            return f"({op} {pexpr(d - 1)} {R.choice([1, 3, 63, 64, 70, -1])})"
        if op == "pyite":
            return f"(pyite {pexpr(d - 1)} {pexpr(d - 1)} {pexpr(d - 1)})"
        return f"({op} {pexpr(d - 1)} {pexpr(d - 1)})"

    def pvariant(e):
        k = R.choice(PC)
        return R.choice([f"(- (+ {e} {k}) {k})", f"(+ 0 {e})", f"(* 1 {e})", f"(neg (neg {e}))",
                         f"(pyite 1 {e} 0)", f"(~ (~ {e}))"])

    for _ in range(1500):
        e = pexpr(R.randint(1, 4))
        b = pvariant(e) if R.random() < .5 else pexpr(R.randint(1, 4))
        out.append((f"(py {e})", f"(py {b})"))
    return out


def main(idol, out_p):
    ps = pairs()
    n = len(ps)
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        json.dump({"rewrites": [{"steps": [{"from": a, "to": b} for a, b in ps]}]}, f)
        inp = f.name
    with open(inp, "rb") as fh:
        r = subprocess.run([idol, "run", os.path.join(HERE, "nf.id")], stdin=fh, capture_output=True)
    os.unlink(inp)
    lines = r.stdout.decode().splitlines()
    got = lines[0] if lines else ""
    want = []
    for i in range(2 * n):
        a = ps[i % n][0]
        b = ps[i % n][1] if i < n else ps[(i + 1) % n][1]
        ka, kb = nfkey(parse(a)), nfkey(parse(b))
        want.append("U" if ka is None or kb is None else ("E" if ka == kb else "D"))
    conflicts = [i for i, (x, y) in enumerate(zip(got, want)) if {x, y} == {"E", "D"}]
    # every pair Idol calls equal, evaluated at 64 random points (edge
    # values included): an equal form must give equal values
    R = random.Random(SEED + 1)
    pts = [{"x": a, "y": b} for a in (0, 1, -1, 2**63 - 1, -(2**63)) for b in (0, -1, 3)]
    pts += [{"x": R.randrange(-(2**63), 2**63), "y": R.randrange(-(2**63), 2**63)} for _ in range(49)]
    wrong_eq = 0
    for i, x in enumerate(got):
        if x != "E":
            continue
        a = parse(ps[i % n][0])
        b = parse(ps[i % n][1] if i < n else ps[(i + 1) % n][1])
        for env in pts:
            try:
                if ev(a, env, [0]) != ev(b, env, [0]):
                    wrong_eq += 1
                    break
            except Exception:
                break
    res = {"seed": SEED, "pairs": 2 * n, "idol_exit": r.returncode,
           "same_verdict": sum(1 for x, y in zip(got, want) if x == y),
           "python": {"equal": want.count("E"), "different": want.count("D"), "undecided": want.count("U")},
           "equal_vs_different_conflicts": len(conflicts), "first_conflicts": conflicts[:10],
           "idol_equal_pairs_evaluated": got.count("E"), "idol_equal_but_values_differ": wrong_eq}
    res["ok"] = r.returncode == 0 and len(got) == 2 * n and not conflicts and wrong_eq == 0
    json.dump(res, open(out_p, "w"), indent=1)
    print(json.dumps(res, indent=1))
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:3]))
