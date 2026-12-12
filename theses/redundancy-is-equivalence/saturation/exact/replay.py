"""Replay the store's saved derivation certificates from the files alone.

Each sealed rewrite in results/store/store_sealed.json lists its steps as
(path, rule id). For each step the replayer takes the subterm at that path
of the current term, rebuilds the rule from results/store/store.json, asks
its forcing schema for a forced value on that exact subterm (premises
checked against the instance and the component's domains), and puts the
value in place, with constants last in every commutative node (store.orient;
the rule's left side is matched in that orientation too). A step flagged 1
matched the commutative node with its children swapped. A step named
"orient" only puts a commutative node's constant last. The certificate holds if every step is forced, every step
lowers cost, and the last term is the one recorded. No solver, no search,
nothing from the run that wrote the files.

    python3 replay.py [RESULTS_DIR]    # default ../results; prints a JSON summary; exit 1 on any failure
"""

import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from bv import parse  # noqa: E402
from forcing import FORCED  # noqa: E402
from rules import schema  # noqa: E402
from store import at, orient, orient_node, put, swapped  # noqa: E402
from synth import cost  # noqa: E402


def tup(x):
    return tuple(tup(y) for y in x) if isinstance(x, list) else x


def main(d):
    S = json.load(open(os.path.join(d, "store", "store.json")))
    rules = {}
    for e in S["entries"]:
        if e["family"] == "term":
            r = e["rule"]
            rr = {"lhs": orient(tup(r["lhs"])), "rhs": tup(r["rhs"]), "choice": [tuple(c) for c in r["choice"]],
                  "premises": [tuple(p) for p in r["premises"]], "text": e["text"]}
            rules[e["id"]] = schema(rr)
    rows = json.load(open(os.path.join(d, "store", "store_sealed.json")))["rewrites"]
    out = {"components": len(rows), "steps": 0, "replayed": 0, "failed": []}
    for row in rows:
        cur, doms = parse(row["before"]), row.get("domains", {})
        ok = True
        for path, rid, sw in row["derivation"]:
            sub = at(cur, tuple(path))
            if rid == "orient":
                if orient_node(sub) == sub:
                    ok = False
                    break
                cur = put(cur, tuple(path), orient_node(sub))
                continue
            out["steps"] += 1
            u = swapped(sub) if sw else sub
            v, val = rules[rid].use(u, doms) if u is not None else (None, None)
            if v != FORCED or cost(val) >= cost(sub):
                ok = False
                break
            cur = put(cur, tuple(path), orient(val))
        if ok and cur == parse(row["after"]):
            out["replayed"] += 1
        else:
            out["failed"].append(row["site"])
    print(json.dumps(out))
    return 0 if not out["failed"] and out["replayed"] == len(rows) else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else
                  os.path.join(HERE, "..", "results")))
