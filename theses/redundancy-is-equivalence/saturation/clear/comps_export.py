"""The front end's output, written once for the Idol store programs: every
C and Idol component store.py rewrites (the held-out sealed half and the
learning half), with its variable domains, in the order store.py uses.

The front ends (Idol, C and Python parsers in exact/units.py) stay in
Python; this file is where their output crosses into CLEAR.

It also writes the steps the store's round 0 learns from, as store.py
builds them: every proved step of the enumeration on the learning half
(results/synth/synth.json, with its component's domains), then every
compiler miss (results/discover/discover.json, no domains).

usage: python3 clear/comps_export.py OUT_DIR IDOL_LIB ROOT...
(the store's pinned roots: idol-lib 8e2a093 twice, then the three repos);
writes OUT_DIR/comps.json and OUT_DIR/learn_steps.json
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "exact"))
from rules import sealed  # noqa: E402
from units import collect_cached, sexpr  # noqa: E402


def main():
    out_dir, idol, roots = sys.argv[1], sys.argv[2], sys.argv[3:]
    out = os.path.join(out_dir, "comps.json")
    units, _ = collect_cached(idol, roots, [])
    comp = {}
    for u in units:
        if u.lang == "py":
            continue
        doms = dict(u.types) if u.lang == "c" else {}
        for name, t in u.comps.items():
            if not isinstance(t, str):
                comp[f"{u.lang} {u.site}:{name}"] = (t, doms)
    rows = []
    for s, (t, d) in sorted(comp.items()):
        rows.append({"site": s, "sealed": 1 if sealed(s) else 0, "term": sexpr(t),
                     "doms": {k: v for k, v in sorted(d.items()) if v != "i64"}})
    with open(out, "w") as f:
        json.dump({"components": rows}, f, indent=0)
    print("components", len(rows), "sealed", sum(r["sealed"] for r in rows))
    res = os.path.join(HERE, "..", "results")
    S = json.load(open(os.path.join(res, "synth", "synth.json")))
    steps = []
    for r in S["rewrites"]:
        if sealed(r["site"]):
            continue
        d = comp.get(r["site"], (None, {}))[1]
        for st in r["steps"]:
            if st.get("proof") in ("nf", "solver"):
                steps.append({"a": st["from"], "b": st["to"], "doms": {k: v for k, v in sorted(d.items()) if v != "i64"},
                              "site": r["site"]})
    D = json.load(open(os.path.join(res, "discover", "discover.json")))
    disc = [{"a": r["lhs"], "b": r["rhs"], "doms": {}, "site": f"discovered:{i}"} for i, r in enumerate(D["misses"])]
    with open(os.path.join(out_dir, "learn_steps.json"), "w") as f:
        json.dump({"enumeration": steps, "discovered": disc}, f, indent=0)
    print("steps", len(steps), "discovered", len(disc))


if __name__ == "__main__":
    main()
