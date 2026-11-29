"""Every equality among every term in the library, at the finest grain,
in one pass instead of one obligation at a time.

  1. collect: every straight-line block and unrolled loop body of every
     definition in idol-lib (harvest.py), every variable's final term;
     a variable name is the same input wherever it appears
  2. fingerprint: evaluate each distinct term once on the resolved
     points; terms with different fingerprints are different (one point
     tells them apart), so only terms in the same bucket can be equal
  3. normal form: inside a bucket, terms with equal exact keys (nf.py)
     are equal; they join with no solver call
  4. solver: one representative per key is decided against each class
     of its bucket (bv.py, Z3); a counterexample goes on the ledger and
     re-splits the bucket
Modes: full (1-4), nonf (no step 3), pairwise (every pair checked on
its own with early-exit evaluation, then the solver; no buckets).

Usage: python3 allpairs.py IDOL_LIB MODE OUT_PREFIX [PYTHON_ROOT ...]
With Python roots, every Python function is read too (pyfront.py) and
its terms join the same pass under the 64-bit observer.
Writes OUT_PREFIX.json (summary) and OUT_PREFIX.classes.json.
"""

import json
import os
import resource
import sys
import time
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))
import harvest as H  # noqa: E402
from nf import nfkey  # noqa: E402
from sem import ev, mix, M64, wrap, parse  # noqa: E402

SKIP = ("graphs", "space", "kernel", "tools", "port", "redundant")


def collect(root):
    terms = {}
    for home in sorted(os.listdir(root)):
        d = os.path.join(root, home)
        if not os.path.isdir(d) or home in SKIP:
            continue
        for fn in sorted(os.listdir(d)):
            if not fn.endswith(".id"):
                continue
            text = open(os.path.join(d, fn), encoding="utf-8", errors="replace").read()
            for dname, lines in H.defs_of(text):
                blocks, loops = H.blocks_of(lines)
                units = [(f"{dname}.b{i}", H.run_block(b)) for i, b in enumerate(blocks)]
                for li, l in enumerate(loops):
                    for k in (1, 2, 4):
                        units.append((f"{dname}.l{li}x{k}", H.run_block(l, k)))
                for un, env in units:
                    for v, t in env.items():
                        if isinstance(t, (int, str)) or H.tsize(t) > 120:
                            continue
                        terms.setdefault(H.sexpr(t), []).append(f"{home}/{fn}:{un}:{v}")
    return terms


def tovars(t, out):
    if isinstance(t, str):
        if not t.lstrip("-").isdigit():
            out.add(t)
        return
    h, *k = t
    for x in (k[1:] if h in ("idx", "call", "pycall", "pyidx") else k):
        tovars(x, out)


def points(names, n=64, seed=0x5EED):
    pts = []
    for i in range(n):
        env = {}
        for v in names:
            h = mix(seed ^ (i << 16) ^ (zlib.crc32(v.encode()) << 24) & M64)
            env[v] = wrap([h % 7 - 3, h & 0xFF, h & 0xFFFFFFFF, h][i % 4])
        pts.append(env)
    return pts


class UF:
    def __init__(self, n):
        self.p = list(range(n))

    def find(self, x):
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b:
            self.p[max(a, b)] = min(a, b)


def main():
    root, mode, outp = sys.argv[1], sys.argv[2], sys.argv[3]
    pyroots = [p for p in sys.argv[4:]]
    t0 = time.perf_counter()
    occ = collect(root)
    pyfiles = 0
    if pyroots:
        from pyfront import collect_py
        pt, pyfiles = collect_py(pyroots)
        for k, v in pt.items():
            occ.setdefault(k, []).extend(v)
    texts = sorted(occ)
    trees = [parse(s) for s in texts]
    names = set()
    for t in trees:
        tovars(t, names)
    pts = points(sorted(names))
    cnt = [0]
    uf = UF(len(texts))
    stats = {"solver_calls": 0, "solver_equal": 0, "solver_differ": 0, "solver_unknown": 0, "solver_s": 0.0,
             "nf_joins": 0, "nf_keys": 0, "nf_toobig": 0, "ledger": 0, "pairs_checked": 0}
    ledger = []

    def solve(i, j):
        from bv import decide  # the solver is loaded only when a bucket needs it
        stats["solver_calls"] += 1
        ts = time.perf_counter()
        v, cx = decide(texts[i], texts[j], 10000)
        stats["solver_s"] += time.perf_counter() - ts
        stats["solver_" + v] += 1
        return v, cx

    if mode == "pairwise":
        for i in range(len(texts)):
            for j in range(i + 1, len(texts)):
                stats["pairs_checked"] += 1
                if uf.find(i) == uf.find(j):
                    continue
                same = True
                for p in pts + ledger:
                    if ev(trees[i], p, cnt) != ev(trees[j], p, cnt):
                        same = False
                        break
                if same:
                    v, cx = solve(i, j)
                    if v == "equal":
                        uf.union(i, j)
                    elif v == "differ" and cx:
                        full = {n: cx.get(n, 0) for n in names}
                        ledger.append(full)
    else:
        fps = [tuple(ev(t, p, cnt) for p in pts) for t in trees]
        buckets = {}
        for i, f in enumerate(fps):
            buckets.setdefault(f, []).append(i)
        work = [b for b in buckets.values() if len(b) > 1]
        while work:
            b = work.pop()
            groups = {}
            if mode == "full":
                for i in b:
                    k = nfkey(trees[i])
                    stats["nf_keys"] += 1
                    if k is None:
                        stats["nf_toobig"] += 1
                        k = ("raw", i)
                    groups.setdefault(k, []).append(i)
                for g in groups.values():
                    for i in g[1:]:
                        if uf.find(i) != uf.find(g[0]):
                            uf.union(i, g[0])
                            stats["nf_joins"] += 1
            else:
                groups = {i: [i] for i in b}
            reps = [g[0] for g in groups.values()]
            classes = []  # representatives decided distinct so far
            split = None
            for r in reps:
                placed = False
                for c in classes:
                    v, cx = solve(c, r)
                    if v == "equal":
                        uf.union(c, r)
                        placed = True
                        break
                    if v == "differ" and cx:
                        full = {n: cx.get(n, 0) for n in names}
                        ledger.append(full)
                        # re-split the bucket on the new point
                        parts = {}
                        for i in b:
                            parts.setdefault(ev(trees[i], full, cnt), []).append(i)
                        if len(parts) > 1:
                            split = [p for p in parts.values() if len(p) > 1]
                            break
                if split is not None:
                    break
                if not placed:
                    classes.append(r)
            if split is not None:
                work.extend(split)
    stats["ledger"] = len(ledger)
    cls = {}
    for i in range(len(texts)):
        cls.setdefault(uf.find(i), []).append(i)
    multi = [c for c in cls.values() if len(c) > 1]
    pairs = sum(len(c) * (len(c) - 1) // 2 for c in multi)
    occs = [sum(len(occ[texts[i]]) for i in c) for c in multi]
    langs = {"idol": sum(1 for t in texts if not t.startswith("(py ")), "python": sum(1 for t in texts if t.startswith("(py "))}
    cross = sum(1 for c in multi if len({texts[i].startswith("(py ") for i in c}) == 2)
    summ = {"mode": mode, "distinct_terms": len(texts), "terms_by_language": langs, "python_files": pyfiles,
            "cross_language_classes": cross, "occurrences": sum(len(v) for v in occ.values()),
            "all_pairs": len(texts) * (len(texts) - 1) // 2, "classes_with_2plus": len(multi),
            "joined_pairs": pairs, "node_evals": cnt[0], "wall_s": round(time.perf_counter() - t0, 3),
            "vmhwm_kb": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, **stats}
    summ["solver_s"] = round(summ["solver_s"], 3)
    json.dump(summ, open(outp + ".json", "w"), indent=1)
    json.dump([{"terms": [texts[i] for i in c], "sites": [s for i in c for s in occ[texts[i]]]}
               for c in sorted(multi, key=lambda c: -len(c))], open(outp + ".classes.json", "w"), indent=1)
    print(json.dumps(summ))


if __name__ == "__main__":
    main()
