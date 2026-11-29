"""Soundness fuzz for the modular and in-range rules of the exact normal
form: random Idol and Python terms with non-power-of-two moduli, grouped
by normal-form key; every group must agree on edge and random inputs."""
import json, random, sys
from collections import defaultdict
from nf import nfkey
from sem import ev, parse

def show(t):
    return t if isinstance(t, str) else "(" + " ".join(show(x) for x in t) + ")"

def gen(r, d, py):
    if d == 0 or r.random() < 0.25:
        return r.choice(["x", "y", "z", str(r.choice([0, 1, 2, 3, 7, 65520, -1, 65521, 255]))])
    ops = ["+", "-", "*", "%", "//", "&", ">>"]
    h = r.choice(ops)
    a = gen(r, d - 1, py)
    if h in ("%", "//"):
        b = str(r.choice([3, 7, 10, 255, 65521, 1 << 16]))
        h = ("py" + h) if py else h
    elif h == "&":
        b = str(r.choice([255, 65535, 7]))
    elif h == ">>":
        b = str(r.choice([1, 4, 16, 63]))
        h = "py>>" if py else h
    else:
        b = gen(r, d - 1, py)
    return (h, a, b)

def main(n, seed, out):
    r = random.Random(seed)
    groups = defaultdict(list)
    for i in range(n):
        py = r.random() < 0.5
        t = gen(r, r.choice([2, 3, 4]), py)
        if py:
            t = ("py", t)
        try:
            groups[nfkey(t)].append(t)
        except Exception:
            pass
    E = [0, 1, -1, 2, 65520, 65521, 65536, (1 << 63) - 1, -(1 << 63), (1 << 32), -(1 << 32)]
    pts = [(a, b, c) for a in E for b in E[:4] for c in E[:3]]
    pts += [tuple(r.randrange(-(1 << 63), 1 << 63) for _ in range(3)) for _ in range(300)]
    bad, checked = [], 0
    for k, ts in groups.items():
        ts = list({show(t): t for t in ts}.values())
        if len(ts) < 2:
            continue
        for t in ts[1:]:
            checked += 1
            for p in pts:
                env = dict(zip("xyz", p))
                if ev(ts[0], env, [0]) != ev(t, env, [0]):
                    bad.append([show(ts[0]), show(t), list(p)])
                    break
    res = {"terms": n, "groups": len(groups), "pairs_checked": checked, "disagree": len(bad), "examples": bad[:5]}
    json.dump(res, open(out, "w"), indent=1)
    print(json.dumps(res)[:600])

if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3])
