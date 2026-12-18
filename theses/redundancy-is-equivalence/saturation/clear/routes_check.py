"""Check clear/routes.id against route_store.py's own selection functions.

Runs the Idol program, then makes the same selections with
exact/route_store.py (frontier, by_weights, by_order, by_bounds) on the
same inputs, with the same integer weights (the same generator, seeded the
same way) and all 720 orders of the six axes, and compares every count and
checksum the Idol program printed. Term check times are read in tenths of
a millisecond on both sides, as the Idol program reads them.

    python3 clear/routes_check.py IDOL TERM_ROUTES.json LEAN_ROUTES.jsonl.gz OUT.json
"""
import gzip
import itertools
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "exact"))
import route_store as R  # noqa: E402

M = (1 << 64) - 1


def signed(v):
    v &= M
    return v - (1 << 64) if v >> 63 else v


def mix(h, b):
    return ((h ^ b) * 1099511628211) & M


MASK = {"propext": 1, "Quot.sound": 2, "Classical.choice": 4}


def hashv(r, axes):
    h = 1469598103934665603
    for n, k in axes:
        v = r["c"][n]
        if k == R.SET:
            v = sum(MASK[a] for a in v)
        h = mix(h, v & M)
    return h


class Lcg:
    def __init__(self, s):
        self.s = s

    def rnd(self, n):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) & M
        return ((self.s >> 33) & 1073741823) % n


def run_idol(idol, term_p, lean_p):
    inp = open(term_p, "rb").read() + b"\n" + gzip.open(lean_p).read()
    r = subprocess.run([idol, "run", os.path.join(HERE, "routes.id")], input=inp, capture_output=True)
    out = {}
    for line in r.stdout.decode().splitlines():
        t = line.split()
        if t and t[0] == "family":
            out[int(t[1])] = {"equalities": int(t[3]), "routes": int(t[5]), "frontier": int(t[7]),
                              "with_ties": int(t[9]), "arrivals_equal_cold": int(t[11]),
                              "selections_agree": [int(t[13]), int(t[15])], "orders": int(t[17]),
                              "sum_weights": int(t[19]), "sum_orders": int(t[21]),
                              "gate_axioms": [int(t[23]), int(t[24])], "no_axioms": [int(t[26]), int(t[27])]}
        elif t and t[0] == "ok":
            out["ok"] = int(t[1])
    return r.returncode, out


def reference(groups, axes, lean):
    names = [n for n, _ in axes]
    cw = co = cb7 = cb0 = 0
    hit7 = hit0 = front = ties = 0
    for g in groups:
        fr = R.frontier(g, axes)
        keys = {R.key(r, axes) for r in fr}
        front += len(fr)
        ties += sum(1 for r in g if R.key(r, axes) in keys)
        lcg = Lcg(7)
        for _ in range(200):
            w = {n: lcg.rnd(1000) + 1 for n in names}
            cw += hashv(R.by_weights(g, w, axes), axes)
        for order in itertools.permutations(names):
            co += hashv(R.by_order(g, list(order), axes), axes)
        if lean:
            w1 = {n: 1 for n in names}
            for b, which in ((R.GATE_AXIOMS, 7), (frozenset(), 0)):
                p = R.by_bounds(g, {"axioms": b}, w1, axes)
                if p is not None:
                    if which == 7:
                        hit7 += 1
                        cb7 += hashv(p, axes)
                    else:
                        hit0 += 1
                        cb0 += hashv(p, axes)
    return {"equalities": len(groups), "routes": sum(len(g) for g in groups), "frontier": front,
            "with_ties": ties, "sum_weights": signed(cw), "sum_orders": signed(co),
            "gate_axioms": [hit7, signed(cb7)], "no_axioms": [hit0, signed(cb0)]}


def main(idol, term_p, lean_p, out_p):
    rc, got = run_idol(idol, term_p, lean_p)
    term = R.load_term(term_p)
    for r in term:
        r["c"]["check_ms"] = round(r["c"]["check_ms"] * 10)
    tg = list(R.group(term).values())
    lg = list(R.group(R.load_lean(lean_p)).values())
    ref = {1: reference(tg, R.TERM_AXES, False), 2: reference(lg, R.LEAN_AXES, True)}
    res = {"idol_exit": rc, "idol": got, "route_store": ref, "compared": {}}
    ok = rc == 0 and got.get("ok") == 1
    for f in (1, 2):
        g = got.get(f, {})
        for k, v in ref[f].items():
            if f == 1 and k in ("gate_axioms", "no_axioms"):
                continue
            same = g.get(k) == v
            res["compared"][f"{f}:{k}"] = same
            ok &= same
        ok &= g.get("arrivals_equal_cold") == g.get("equalities")
        a, b = g.get("selections_agree", [0, 1])
        ok &= a == b and b > 0
    res["ok"] = bool(ok)
    json.dump(res, open(out_p, "w"), indent=1)
    print(json.dumps(res, indent=1))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:5]))
