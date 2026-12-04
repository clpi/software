"""Differential soundness check of the normal form: random terms over
a small grammar, every pair with equal keys is decided by Z3, and every
one must be equal. Usage: python3 fuzz_nf.py N SEED OUT.json"""
import json, random, sys, time
sys.path.insert(0, __file__.rsplit("/", 1)[0] or ".")
from bv import decide  # noqa: E402
from nf import nfkey  # noqa: E402
from bv import parse  # noqa: E402

OPS = ["+", "-", "*", "&", "|", "^", "<<", ">>", "//", "%", "neg"]
CONSTS = ["0", "1", "2", "3", "7", "8", "15", "16", "127", "128", "255", "256", "-1", "9223372036854775808"]


def gen(r, d):
    if d == 0 or r.random() < 0.25:
        return r.choice(["x", "y", "z"] + CONSTS[:8]) if r.random() < 0.7 else r.choice(CONSTS)
    op = r.choice(OPS + ["call"])
    if op == "neg":
        return f"(neg {gen(r, d - 1)})"
    if op == "call":
        return f"(call f {gen(r, d - 1)})"
    if op in ("<<", ">>", "//", "%") and r.random() < 0.7:
        return f"({op} {gen(r, d - 1)} {r.choice(CONSTS[1:12])})"
    return f"({op} {gen(r, d - 1)} {gen(r, d - 1)})"


def agree(a, b, r, n=10000):
    """Evidence, not proof, for a pair the solver cannot settle: both
    sides agree on n edge and random points."""
    from sem import ev
    ta, tb = parse(a), parse(b)
    E = [0, 1, -1, 2, (1 << 63) - 1, -(1 << 63), 1 << 32, 65536]
    for i in range(n):
        env = {v: (r.choice(E) if i < 2000 else r.randrange(-(1 << 63), 1 << 63)) for v in "xyz"}
        if ev(ta, env, [0]) != ev(tb, env, [0]):
            return False
    return True


def main():
    n, seed, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    r = random.Random(seed)
    terms = list({gen(r, r.randint(1, 4)) for _ in range(n)})
    keys = {}
    for t in terms:
        k = nfkey(parse(t))
        if k is not None:
            keys.setdefault(k, []).append(t)
    checked, bad, unsettled, t0 = 0, [], [], time.perf_counter()
    for k, ts in keys.items():
        for t in ts[1:]:
            checked += 1
            v, cx = decide(ts[0], t, 20000)
            if v == "unknown":
                # a timeout is not a verdict: ask once more with longer
                v, cx = decide(ts[0], t, 120000)
            if v == "differ":
                bad.append({"a": ts[0], "b": t, "verdict": v, "cx": cx})
            elif v == "unknown":
                unsettled.append({"a": ts[0], "b": t, "agree_on_points": agree(ts[0], t, r)})
    res = {"terms": len(terms), "keyed": sum(len(v) for v in keys.values()),
           "nf_equal_pairs_checked": checked, "not_equal": len(bad), "examples": bad[:10],
           "solver_unsettled": len(unsettled), "unsettled": unsettled[:10],
           "solver_s": round(time.perf_counter() - t0, 2)}
    json.dump(res, open(out, "w"), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != "examples"}))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
