"""A lasting, append-only equivalence index: new code joins the graph on
arrival, and nothing already written is ever rewritten.

The index is one JSON-lines file. Every line is appended, never edited:
  {"hdr": ...}                        points seed and count, written once
  {"id": n, "t": term, "fp": ..., "key": ..., "tag": ..., "sites": [...]}
                                      a term the index had not seen
  {"join": [a, b], "how": "nf"|"solver", "tag": ...}
                                      a and b denote the same function
  {"site": n, "sites": [...], "tag": ...}
                                      more places the term n occurs
Replaying the lines rebuilds the classes. A term's fingerprint depends
only on its own variables (points are drawn per variable name), so a
fingerprint written today stays valid for every later arrival.

Joins come from two sources only: equal exact normal-form keys (nf.py,
sound by Lean Modular/Saturation and the fuzz gates), or a solver proof
(bv.py). A key alone never splits: different keys with equal
fingerprints go to the solver, as in the one pass.

Usage:
  python3 index.py add INDEX TAG IDOL_LIB [PYTHON_ROOT ...]
  python3 index.py check INDEX
  python3 index.py classes INDEX OUT.json
"""

import hashlib
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from allpairs import UF, collect, points, tovars  # noqa: E402
from nf import nfkey  # noqa: E402
from sem import ev, parse  # noqa: E402

SEED, NPTS = 0x5EED, 64


def fingerprint(tree):
    names = set()
    tovars(tree, names)
    pts = points(sorted(names), NPTS, SEED)
    cnt = [0]
    vals = ",".join(str(ev(tree, p, cnt)) for p in pts)
    return hashlib.sha256(vals.encode()).hexdigest()[:32]


def keyof(tree):
    k = nfkey(tree)
    return None if k is None else hashlib.sha256(repr(k).encode()).hexdigest()[:32]


class Index:
    def __init__(self, path):
        self.path = path
        self.terms = {}      # term text -> id
        self.rows = []       # id -> row
        self.joins = []
        self.uf = None
        if os.path.exists(path):
            for line in open(path, encoding="utf-8"):
                r = json.loads(line)
                if "id" in r:
                    assert r["id"] == len(self.rows), "ids must be dense and in order"
                    self.rows.append(r)
                    self.terms[r["t"]] = r["id"]
                elif "join" in r:
                    self.joins.append(r)
        self.rebuild()

    def rebuild(self):
        self.uf = UF(len(self.rows))
        for j in self.joins:
            self.uf.union(*j["join"])
        self.bykey, self.byfp = {}, {}
        for r in self.rows:
            if r["key"]:
                self.bykey.setdefault(r["key"], r["id"])
            self.byfp.setdefault(r["fp"], []).append(r["id"])

    def append(self, out, r):
        out.write(json.dumps(r, separators=(",", ":")) + "\n")


def gather(idol, pyroots):
    occ = collect(idol)
    if pyroots:
        from pyfront import collect_py
        pt, _ = collect_py(pyroots)
        for k, v in pt.items():
            occ.setdefault(k, []).extend(v)
    return occ


def add(path, tag, idol, pyroots):
    t0 = time.perf_counter()
    ix = Index(path)
    occ = gather(idol, pyroots)
    t1 = time.perf_counter()
    new = sorted(t for t in occ if t not in ix.terms)
    st = {"tag": tag, "terms_seen": len(occ), "terms_new": len(new), "joins_nf": 0, "joins_solver": 0,
          "solver_calls": 0, "solver_unknown": 0, "new_classes": 0, "joined_existing": 0,
          "site_lines": 0, "index_terms_before": len(ix.rows)}
    joined = []
    with open(path, "a", encoding="utf-8") as out:
        if not ix.rows:
            ix.append(out, {"hdr": {"seed": SEED, "points": NPTS, "format": 1}})
        for t in new:
            tree = parse(t)
            fp, key = fingerprint(tree), keyof(tree)
            i = len(ix.rows)
            row = {"id": i, "t": t, "fp": fp, "key": key, "tag": tag, "sites": occ[t]}
            ix.append(out, row)
            ix.rows.append(row)
            ix.terms[t] = i
            ix.uf.p.append(i)
            bucket = ix.byfp.setdefault(fp, [])
            target, how = None, None
            if key and key in ix.bykey:
                target, how = ix.bykey[key], "nf"
            elif bucket:
                from bv import decide
                seen = set()
                for b in bucket:
                    rb = ix.uf.find(b)
                    if rb in seen:
                        continue
                    seen.add(rb)
                    st["solver_calls"] += 1
                    v, _ = decide(ix.rows[rb]["t"], t, 10000)
                    if v == "equal":
                        target, how = rb, "solver"  # the witness is the pair decided
                        break
                    if v == "unknown":
                        st["solver_unknown"] += 1
            if key:
                ix.bykey.setdefault(key, i)
            bucket.append(i)
            if target is not None:
                ix.uf.union(target, i)
                j = {"join": [target, i], "how": how, "tag": tag}
                ix.append(out, j)
                ix.joins.append(j)
                st["joins_" + how] += 1
                if ix.rows[target]["tag"] != tag:
                    st["joined_existing"] += 1
                    joined.append([ix.rows[ix.uf.find(target)]["t"], t, occ[t][:2]])
            else:
                st["new_classes"] += 1
        for t in sorted(occ):
            i = ix.terms[t]
            if ix.rows[i]["tag"] != tag:
                old = set(ix.rows[i]["sites"])
                more = [s for s in occ[t] if s not in old]
                if more:
                    ix.append(out, {"site": i, "sites": more, "tag": tag})
                    st["site_lines"] += 1
    st["gather_s"] = round(t1 - t0, 3)
    st["index_s"] = round(time.perf_counter() - t1, 3)
    st["joined_existing_examples"] = joined[:10]
    print(json.dumps(st))
    return st


def check(path):
    """Replay the file and re-derive every line: fingerprints and keys
    recomputed from the term, every nf join's two keys equal, every
    solver join re-decided."""
    ix = Index(path)
    bad = []
    for r in ix.rows:
        tree = parse(r["t"])
        if fingerprint(tree) != r["fp"] or keyof(tree) != r["key"]:
            bad.append(["row", r["id"]])
    solver = 0
    for j in ix.joins:
        a, b = (ix.rows[x] for x in j["join"])
        if a["fp"] != b["fp"]:
            bad.append(["fp", j["join"]])
        elif j["how"] == "nf":
            if not a["key"] or a["key"] != b["key"]:
                bad.append(["nf", j["join"]])
        else:
            from bv import decide
            solver += 1
            if decide(a["t"], b["t"], 60000)[0] != "equal":
                bad.append(["solver", j["join"]])
    res = {"rows": len(ix.rows), "joins": len(ix.joins), "solver_rechecked": solver, "bad": bad}
    print(json.dumps(res))
    return res


def classes(path, out):
    ix = Index(path)
    cl = {}
    for r in ix.rows:
        cl.setdefault(ix.uf.find(r["id"]), []).append(r["t"])
    res = sorted(sorted(v) for v in cl.values() if len(v) > 1)
    json.dump(res, open(out, "w"), indent=1)
    print(json.dumps({"classes_2plus": len(res), "joined_pairs": sum(len(c) - 1 for c in res)}))


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "add":
        add(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5:])
    elif cmd == "check":
        check(sys.argv[2])
    elif cmd == "classes":
        classes(sys.argv[2], sys.argv[3])
