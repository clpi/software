"""Python's side of clear/synth_main.id: exact/synth.py's own plan,
library and lookup (no proof) on every subterm of every component in
results/clear/comps.json, printed in synth_main.id's form, one line per
distinct subterm and input domains in the search.

usage: python3 clear/synth_ref.py results/clear/comps.json > OUT
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "exact"))
import synth  # noqa: E402
from sem import parse  # noqa: E402
from units import sexpr  # noqa: E402


def main():
    t0 = time.time()
    comps = json.load(open(sys.argv[1]))["components"]
    sy = synth.Synth()
    jobs, seen = [], set()
    for c in comps:
        t = parse(c["term"])
        if isinstance(t, str):
            continue
        for s in synth.subterms(t, set()):
            ins, _ = synth.leaves(s, (set(), set()))
            d = {x: c["doms"][x] for x in ins if isinstance(x, str) and x in c["doms"] and c["doms"][x] != "i64"}
            key = (s, tuple(sorted(d.items())))
            if key not in seen:
                seen.add(key)
                jobs.append((s, d))
    groups = {}
    for s, d in jobs:
        pl = sy.plan(s, d)
        if pl is not None:
            groups.setdefault(pl[0], []).append((s, d, pl))
    ncand = 0
    for lk in sorted(groups, key=repr):
        vals = sy.inputs(lk)
        hks = [sy.behaviour(s, pl, vals) for s, d, pl in groups[lk]]
        lib = sy.library(lk, set(hks))
        for (s, d, (lk2, ins, names, c0)), hk in zip(groups[lk], hks):
            hit = lib.get(hk)
            out = "-"
            if hit is not None:
                cand = synth.replace(hit[1], {n: x for x, n in names.items()})
                if synth.cost(cand) < c0:
                    out = sexpr(cand)
                    ncand += 1
            ds = "".join(f"{x}={v}," for x, v in sorted(d.items()))
            print(f"S\t{sexpr(s)}\t{ds}\t{out}")
    print(f"T in_search {sum(len(g) for g in groups.values())} libraries {len(groups)} candidates {ncand} "
          f"seconds {round(time.time() - t0)}")


if __name__ == "__main__":
    main()
