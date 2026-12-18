"""One append-only proof-route store over two kinds of proof: the term
rewrites' routes from routes.py, and the Lean theorems' routes that the
idol-theorems route search recorded (Routes.lean, its receipts).

A route is a witness that one equality or theorem holds, with a cost on
named axes. An axis is a name with an order: a number (less is better)
or a set (a subset is better; the axioms a Lean proof uses). Each family
of equalities has its own axes, and every selection below takes the axes
as a parameter, so one selector serves both.

What is checked (exit 1 on any failure):
  1. Append equals cold. Routes arrive one at a time, in the methods'
     own order and in 20 random orders; only the frontier is kept, never
     the routes it drops; after every arrival order the kept frontier
     equals the frontier of all routes at once, for every equality.
  2. Frontier selection equals full selection: 200 random weightings and
     200 random lexicographic orders per equality pick the same cost from
     the frontier as from all routes; bounds too, on the gates' three
     axioms and on no axioms.
  3. The frontier count matches the one idol-theorems computed itself
     (receipts/routes/gate.txt: 3,685), a check that two separate
     implementations agree. Its count keeps every route whose cost ties a
     frontier cost; this store keeps one route per distinct cost, so both
     counts are reported and the tie-inclusive one is compared.

Usage: route_store.py LEAN_ROUTES.jsonl.gz TERM_ROUTES.json OUT.json
"""
import gzip
import hashlib
import json
import random
import sys
import time

NUM, SET = "num", "set"
LEAN_AXES = (("steps", NUM), ("bytes", NUM), ("lines", NUM), ("heartbeats", NUM),
             ("term_nodes", NUM), ("axioms", SET))
TERM_AXES = (("cycles", NUM), ("steps", NUM), ("rules", NUM), ("check_ms", NUM),
             ("bytes", NUM), ("trust", NUM))
GATE_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})


def le(a, b, kind):
    if kind == NUM:
        return a <= b
    return frozenset(a).issubset(b)


def dominates(x, y, axes):
    """x matches or beats y on every axis and the two differ."""
    return all(le(x["c"][n], y["c"][n], k) for n, k in axes) and key(x, axes) != key(y, axes)


def key(r, axes):
    return tuple(r["c"][n] if k == NUM else tuple(sorted(r["c"][n])) for n, k in axes)


def scalar(v, kind):
    return v if kind == NUM else len(v)


def add(front, r, axes):
    """Append R to a frontier; returns the new frontier. Dropped routes are
    gone for good, which is what the cold comparison checks is safe."""
    if any(dominates(o, r, axes) or key(o, axes) == key(r, axes) for o in front):
        return front
    return [o for o in front if not dominates(r, o, axes)] + [r]


def frontier(routes, axes):
    out = []
    for r in routes:
        out = add(out, r, axes)
    return out


def by_weights(routes, w, axes):
    return min(routes, key=lambda r: (sum(w[n] * scalar(r["c"][n], k) for n, k in axes), key(r, axes)))


def by_order(routes, order, axes):
    kinds = dict(axes)
    # every requested axis in turn, then the full cost only to break a
    # tie that remains after all of them
    return min(routes, key=lambda r: tuple(
        scalar(r["c"][n], kinds[n]) for n in order) + (key(r, axes),))


def by_bounds(routes, bounds, w, axes):
    kinds = dict(axes)
    ok = [r for r in routes if all(le(r["c"][n], b, kinds[n]) for n, b in bounds.items())]
    return by_weights(ok, w, axes) if ok else None


def self_check():
    """Small cases with known answers: a lexicographic order uses its
    second axis before the fixed axis order; a set axis orders by subset."""
    ax = (("a", NUM), ("b", NUM), ("x", SET))
    r1 = {"c": {"a": 1, "b": 5, "x": frozenset()}}
    r2 = {"c": {"a": 1, "b": 2, "x": frozenset({"p"})}}
    return (by_order([r1, r2], ["a", "x"], ax) is r1 and by_order([r1, r2], ["a", "b"], ax) is r2
            and frontier([r1, r2], ax) == [r1, r2]
            and dominates({"c": {"a": 1, "b": 2, "x": frozenset()}}, r2, ax)
            and by_bounds([r1, r2], {"x": frozenset()}, {"a": 1, "b": 1, "x": 1}, ax) is r1)


def load_lean(p):
    rows = []
    with gzip.open(p, "rt") as f:
        for i, line in enumerate(f):
            r = json.loads(line)
            c = dict(r["cost"])
            c["axioms"] = frozenset(c["axioms"])
            c["steps"] = r["steps"]
            rows.append({"eq": r["equality"], "method": r["route_kind"], "c": c, "i": i})
    return rows


def load_term(p):
    d = json.load(open(p))
    rows = []
    for k, rs in d["routes"].items():
        for i, r in enumerate(rs):
            rows.append({"eq": "term:" + k, "method": r.get("method", r["kind"]),
                         "c": {n: r[n] for n, _ in TERM_AXES}, "i": i})
    return rows


def group(rows):
    g = {}
    for r in rows:
        g.setdefault(r["eq"], []).append(r)
    return g


def main(lean_p, term_p, out_p):
    t0 = time.time()
    lean, term = load_lean(lean_p), load_term(term_p)
    fams = {"lean": (group(lean), LEAN_AXES), "term": (group(term), TERM_AXES)}
    rng = random.Random(1)
    res = {"inputs": {"lean_routes": lean_p, "lean_sha256": hashlib.sha256(open(lean_p, "rb").read()).hexdigest(),
                      "term_routes": term_p, "term_sha256": hashlib.sha256(open(term_p, "rb").read()).hexdigest()}}
    ok = self_check()
    res["self_check"] = ok
    for fam, (g, axes) in fams.items():
        names = [n for n, _ in axes]
        cold = {k: frontier(v, axes) for k, v in g.items()}
        ck = {k: sorted(key(r, axes) for r in f) for k, f in cold.items()}
        # 1. arrival orders: method order (first-seen order of methods), then 20 shuffles
        morder = []
        for r in sorted(g and [r for v in g.values() for r in v], key=lambda r: r["i"]):
            if r["method"] not in morder:
                morder.append(r["method"])
        orders_same = 0
        n_orders = 21
        t1 = time.perf_counter()
        for o in range(n_orders):
            same = True
            for k, v in g.items():
                seq = sorted(v, key=lambda r: (morder.index(r["method"]), r["i"])) if o == 0 else rng.sample(v, len(v))
                f = []
                for r in seq:
                    f = add(f, r, axes)
                same &= sorted(key(r, axes) for r in f) == ck[k]
            orders_same += same
        append_ms = (time.perf_counter() - t1) * 1000 / n_orders
        # 2. selections
        agree = checks = 0
        t2 = time.perf_counter()
        for _ in range(200):
            w = {n: rng.random() ** 3 for n in names}
            order = names[:]
            rng.shuffle(order)
            for k, v in g.items():
                checks += 2
                agree += key(by_weights(cold[k], w, axes), axes) == key(by_weights(v, w, axes), axes)
                agree += key(by_order(cold[k], order, axes), axes) == key(by_order(v, order, axes), axes)
        reselect_us = (time.perf_counter() - t2) * 1e6 / (200 * len(g) * 2)
        bounded = {}
        if fam == "lean":
            w1 = {n: 1.0 for n in names}
            for label, b in (("gate_axioms", GATE_AXIOMS), ("no_axioms", frozenset())):
                hit = 0
                for k, v in g.items():
                    a, bb = by_bounds(cold[k], {"axioms": b}, w1, axes), by_bounds(v, {"axioms": b}, w1, axes)
                    checks += 1
                    same = (a is None and bb is None) or (a is not None and bb is not None and key(a, axes) == key(bb, axes))
                    agree += same
                    hit += a is not None
                bounded[label] = hit
            # what an axiom-free bound buys: theorems whose current proof uses
            # an axiom but which have an axiom-free route
            cur = {k: next((r for r in v if r["method"] == "lean-current"), None) for k, v in g.items()}
            bounded["current_uses_axioms_but_free_route_exists"] = sum(
                1 for k, v in g.items() if cur[k] is not None and cur[k]["c"]["axioms"]
                and any(not r["c"]["axioms"] for r in v))
        fr_n = sum(len(f) for f in cold.values())
        fr_ties = sum(1 for k, v in g.items() for r in v if key(r, axes) in set(ck[k]))
        res[fam] = {"axes": [f"{n}:{k}" for n, k in axes], "equalities": len(g),
                    "routes": sum(len(v) for v in g.values()), "frontier_routes": fr_n, "frontier_routes_with_cost_ties": fr_ties,
                    "methods": len(morder),
                    "arrival_orders_equal_to_cold": f"{orders_same}/{n_orders}",
                    "append_all_ms": round(append_ms, 1),
                    "selections_agree": f"{agree}/{checks}", "reselect_us_per_equality": round(reselect_us, 2),
                    "bounded_selections": bounded}
        ok &= orders_same == n_orders and agree == checks
    # 3. the lean family's frontier against idol-theorems' own count
    res["lean"]["frontier_reported_by_idol_theorems"] = 3685
    res["lean"]["frontier_matches_idol_theorems"] = res["lean"]["frontier_routes_with_cost_ties"] == 3685
    ok &= res["lean"]["frontier_matches_idol_theorems"]
    res["wall_s"] = round(time.time() - t0, 1)
    res["ok"] = bool(ok)
    json.dump(res, open(out_p, "w"), indent=1)
    print(json.dumps(res, indent=1))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:4]))
