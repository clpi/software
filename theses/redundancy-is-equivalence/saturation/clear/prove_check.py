"""Check clear/prove.id, Idol's rule prover, against z3.

1. Idol proves every term rule in results/store/store.json with its own
   normal form and its own CDCL solver over bit-blasted 64-bit terms; the
   store's proofs came from z3 (exact/rules.py). Every rule must come out
   proved.
2. Soundness controls: rules made false on purpose. A seeded set of
   mutants (an operator on the right side changed, a template changed, a
   hole renamed, a premise dropped) is judged by Idol and by
   exact/rules.py's z3 prover. Idol may prove a mutant only where z3
   proves it too; a z3 refutation Idol also reports as refuted counts as
   agreement, and every mutant z3 refutes must be one Idol does not prove.
   False rules found in review (REGRESSIONS) ride along with the mutants.

    python3 clear/prove_check.py IDOL PROVE_ID STORE_JSON OUT.json
"""
import copy
import json
import os
import random
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "exact"))
from rules import prove, symbolic_rhs  # noqa: E402

SEED = 20261218
BIN = {"+": ["-", "^", "|"], "-": ["+"], "&": ["|", "^"], "|": ["&", "^"], "^": ["|", "&", "+"],
       "*": ["+"], "<<": [">>"], ">>": ["<<"]}
UN = {"neg": "~", "~": "neg"}
# false rules found in review, kept as fixed mutants: (1 << s) & 1 is 1 at
# s = 64 (shifts take s mod 64), so it is not 0 for every positive s
REGRESSIONS = [
    {"lhs": ["&", ["<<", "1", "$0"], "1"], "rhs": ["#lit", 0], "choice": [["lit", 0]], "premises": [["pos", "$0"]]},
    {"lhs": [">>", ["<<", "?0", "$0"], "$0"], "rhs": "?0", "choice": [], "premises": [["pos", "$0"]]},
]
TSWAP = {"id": "inc", "dec": "id", "inc": "dec", "neg": "not", "not": "neg", "log2": "id"}


def tup(t):
    return t if isinstance(t, (str, int)) else tuple(tup(x) for x in t)


def run_idol(idol, prove_id, entries):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        json.dump({"entries": entries}, f)
        inp = f.name
    try:
        t0 = time.perf_counter()
        with open(inp, "rb") as fh:
            r = subprocess.run([idol, "run", prove_id], stdin=fh, capture_output=True)
        sec = time.perf_counter() - t0
    finally:
        os.unlink(inp)
    lines = r.stdout.decode().splitlines()
    return r.returncode, (lines[0] if lines else ""), (lines[1] if len(lines) > 1 else ""), sec


def nodes(t, path=()):
    if isinstance(t, list):
        yield path, t
        for i, x in enumerate(t[1:], 1):
            yield from nodes(x, path + (i,))


def at(t, path):
    for i in path:
        t = t[i]
    return t


def mutate(rule, R):
    r = copy.deepcopy(rule)
    kinds = []
    ops = [(p, n) for p, n in nodes(r["rhs"]) if n[0] in BIN or n[0] in UN]
    if ops:
        kinds.append("operator")
    if any(c[0] in TSWAP for c in r.get("choice", [])):
        kinds.append("template")
    holes = sorted({x for _, n in nodes(r["lhs"]) for x in n[1:] if isinstance(x, str) and x.startswith("?")})
    if len(holes) > 1:
        kinds.append("hole")
    if r.get("premises"):
        kinds.append("premise")
    if not kinds:
        return None, None
    k = R.choice(kinds)
    if k == "operator":
        p, n = R.choice(ops)
        n[0] = UN[n[0]] if n[0] in UN else R.choice(BIN[n[0]])
    elif k == "template":
        cs = [c for c in r["choice"] if c[0] in TSWAP]
        c = R.choice(cs)
        c[0] = TSWAP[c[0]]
    elif k == "hole":
        a, b = R.sample(holes, 2)
        spots = [(p, i) for p, n in nodes(r["rhs"]) for i, x in enumerate(n[1:], 1) if x == a]
        if not spots:
            if r["rhs"] == a:
                r["rhs"] = b
                return r, k
            return None, None
        p, i = R.choice(spots)
        at(r["rhs"], p)[i] = b
    else:
        r["premises"].pop(R.randrange(len(r["premises"])))
    return r, k


def main(idol, prove_id, store, out_p):
    E = [e for e in json.load(open(store))["entries"] if e["family"] == "term"]
    code, verd, summary, sec = run_idol(idol, prove_id, E)
    res = {"rules": len(E), "idol_exit": code, "idol_summary": summary, "idol_seconds": round(sec, 2),
           "proved": verd.count("P"), "not_proved": [E[i]["id"] for i, v in enumerate(verd) if v != "P"]}
    R = random.Random(SEED)
    muts, kinds = [], []
    for e in E:
        m, k = mutate(e["rule"], R)
        if m is not None:
            muts.append({"family": "term", "id": e["id"] + ":" + k, "rule": m, "premises": m["premises"]})
            kinds.append(k)
    for i, g in enumerate(REGRESSIONS):
        muts.append({"family": "term", "id": f"regression{i}", "rule": copy.deepcopy(g), "premises": g["premises"]})
        kinds.append("regression")
    mcode, mverd, msum, msec = run_idol(idol, prove_id, muts)
    t0 = time.perf_counter()
    z = []
    for m in muts:
        r = m["rule"]
        lhs = tup(r["lhs"])
        choice = [tuple(c) for c in r.get("choice", [])]
        rhs = symbolic_rhs(tup(r["rhs"]), [(n, str(p)) if n == "lit" else (n, p) for n, p in choice])
        prems = [tuple(p) for p in r["premises"]]
        try:
            z.append(prove(lhs, rhs, choice, prems, timeout=4000))
        except Exception as ex:  # a mutant z3 cannot state
            z.append("error: " + type(ex).__name__)
    zsec = time.perf_counter() - t0
    false_proofs = [muts[i]["id"] for i, (a, b) in enumerate(zip(mverd, z)) if a == "P" and b != "proved"]
    tally = {}
    for a, b, k in zip(mverd, z, kinds):
        key = f"idol {a} / z3 {b if not b.startswith('error') else 'error'}"
        tally[key] = tally.get(key, 0) + 1
    res.update({"mutants": len(muts), "mutant_kinds": {k: kinds.count(k) for k in sorted(set(kinds))},
                "mutant_idol_exit": mcode, "mutant_idol_summary": msum, "mutant_idol_seconds": round(msec, 2),
                "mutant_z3_seconds": round(zsec, 2), "verdicts": tally,
                "z3_refuted": sum(1 for b in z if b == "refuted"),
                "z3_refuted_idol_rejects": sum(1 for a, b in zip(mverd, z) if b == "refuted" and a != "P"),
                "z3_refuted_idol_refutes": sum(1 for a, b in zip(mverd, z) if b == "refuted" and a == "R"),
                "idol_refutes_z3_proves": [muts[i]["id"] for i, (a, b) in enumerate(zip(mverd, z))
                                           if a == "R" and b == "proved"],
                "false_proofs": false_proofs})
    res["ok"] = (code == 0 and res["proved"] == len(E) and len(verd) == len(E) and mcode == 0
                 and len(mverd) == len(muts) and not false_proofs and not res["idol_refutes_z3_proves"]
                 and res["z3_refuted"] == res["z3_refuted_idol_rejects"])
    json.dump(res, open(out_p, "w"), indent=1)
    print(json.dumps(res, indent=1))
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:5]))
