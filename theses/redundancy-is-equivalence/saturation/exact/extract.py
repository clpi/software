"""Rewrite every proven class to its cheapest member, and measure it.

For every class the one pass proved (results/allpairs/x_full.classes.json),
each member is costed by the operators it evaluates once shared
subterms are computed once (the size of its DAG). Every site that holds
a dearer member could hold the cheapest one instead: the class is proved,
so the rewrite keeps behaviour exactly, at the finest grain. For loops
and functions matched within one language (results/loops.json), the
matched components of each side are costed the same way, per iteration
for a loop.

Sites are source sites only: the harvester's two- and four-fold unrolled
loop bodies are left out. Static operator counts, not timings: what a rewrite removes from the
source, before any compiler sees it.

Usage: python3 extract.py IDOL_LIB CLASSES.json LOOPS.json OUT.json [PY_ROOT ...]
"""

import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))
from allpairs import collect  # noqa: E402
from sem import parse  # noqa: E402


def dag_ops(t):
    seen = set()

    def go(u):
        if isinstance(u, str):
            return
        key = repr(u)
        if key in seen:
            return
        seen.add(key)
        h, *k = u
        for x in (k[1:] if h in ("idx", "call", "pycall", "pyidx") else k):
            go(x)

    go(t)
    return len(seen)


def main():
    idol, classes_p, loops_p, out = sys.argv[1:5]
    pyroots = sys.argv[5:]
    occ = collect(idol)
    if pyroots:
        from pyfront import collect_py
        pt, _ = collect_py(pyroots)
        for k, v in pt.items():
            occ.setdefault(k, []).extend(v)
    # a loop body unrolled two or four times by the harvester is not in
    # the source: only blocks and once-run bodies are sites to rewrite
    synth = re.compile(r"\.l\d+x[24]:")
    occ = {t: [s for s in ss if not synth.search(s)] for t, ss in occ.items()}
    rows, before, after, sites_changed = [], 0, 0, 0
    for c in json.load(open(classes_p)):
        langs = {}
        for t in c["terms"]:
            langs.setdefault("py" if t.startswith("(py ") else "idol", []).append(t)
        for lang, ts in langs.items():
            if len(ts) < 2:
                continue
            cost = {t: dag_ops(parse(t)) for t in ts}
            best = min(ts, key=lambda t: (cost[t], len(t), t))
            members = []
            for t in ts:
                n = len(occ.get(t, []))
                before += cost[t] * n
                after += cost[best] * n
                if t != best and cost[t] > cost[best]:
                    sites_changed += n
                members.append({"term": t, "ops": cost[t], "sites": occ.get(t, [])})
            saved = sum((m["ops"] - cost[best]) * len(m["sites"]) for m in members)
            if saved:
                rows.append({"language": lang, "cheapest": best, "ops": cost[best], "saved_ops": saved,
                             "members": members})
    rows.sort(key=lambda r: -r["saved_ops"])
    unit_rows = []
    if os.path.exists(loops_p):
        for m in json.load(open(loops_p))["matches"]:
            la, lb = m["a"].split()[0], m["b"].split()[0]
            if la != lb or m["level"] not in ("run", "fn"):
                continue
            unit_rows.append({"level": m["level"], "a": m["a"], "b": m["b"],
                              "a_ops": m.get("a_ops"), "b_ops": m.get("b_ops")})
        unit_rows = [r for r in unit_rows if r["a_ops"] is not None and r["a_ops"] != r["b_ops"]]
        for r in unit_rows:
            r["saved_ops"] = abs(r["a_ops"] - r["b_ops"])
            r["cheaper"] = r["a"] if r["a_ops"] < r["b_ops"] else r["b"]
        unit_rows.sort(key=lambda r: -r["saved_ops"])
    res = {"term_classes_with_savings": len(rows), "sites_rewritten": sites_changed,
           "ops_before": before, "ops_after": after, "ops_saved": before - after,
           "unit_pairs_with_savings": len(unit_rows),
           "unit_ops_saved": sum(r["saved_ops"] for r in unit_rows),
           "terms": rows, "units": unit_rows}
    json.dump(res, open(out, "w"), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k not in ("terms", "units")}))


if __name__ == "__main__":
    main()
