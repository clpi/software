"""Every proof route of every proved equality, chosen under any weighting.

The store proves a component equal to a cheaper form by one derivation
(bottom-up, cheapest rule first). That is one route among many: other
rule orders reach other forms, or the same form by other steps; the
normal form and the solver prove some of them whole. This keeps them all.

A route is a target term and a proof of `source = target`, with a cost
vector measured on it:

  cycles      the target's cost (what the rewrite buys)
  steps       rule steps in the derivation (0 for a whole proof)
  rules       distinct rules it relies on
  check_ms    time to check it from nothing but its certificate
  bytes       size of its certificate
  trust       0 replayed rules only (each rule proved at 64 bits once),
              1 normal form, 2 SMT solver on the whole term

Selection is a parameter, not a choice made once: any nonnegative weight
vector, any lexicographic order of the axes, or bounds on some axes then
weights on the rest. All three choose from the stored Pareto frontier,
which holds every route no other route beats on every axis, so
reweighting re-selects without proving anything again. Weights alone
cannot reach a frontier route that lies above the lower convex hull; the
lexicographic and bounded selections do, and those routes are counted.

Routes are appended, never replaced. When rules or a strategy are
appended, only the equalities whose source holds an operator one of the
new rules can match are searched again, and the new routes join the old
ones (retroactive search). A gate checks that this gives exactly the
routes a cold search with everything gives.

Usage: python3 routes.py RESULTS_DIR OUT.json
"""

import itertools
import json
import os
import random
import sys
import time

EXACT = os.environ.get("EXACT_DIR") or os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, EXACT)
from bv import decide, parse  # noqa: E402
from forcing import FORCED  # noqa: E402
from nf import nfkey  # noqa: E402
from store import check_derivation, cost, orient, orient_node, oriented_schema, swapped  # noqa: E402
from synth import OPS  # noqa: E402
from units import sexpr  # noqa: E402

AXES = ("cycles", "steps", "rules", "check_ms", "bytes", "trust")


def tup(x):
    return tuple(tup(y) for y in x) if isinstance(x, list) else x


def load_rules(store_json):
    """The store's term rules, rebuilt from the saved file alone, with the
    round each joined in."""
    out = []
    for e in json.load(open(store_json))["entries"]:
        if e["family"] != "term":
            continue
        r = e["rule"]
        out.append({"lhs": orient(tup(r["lhs"])), "rhs": tup(r["rhs"]), "choice": [tuple(c) for c in r["choice"]],
                    "premises": [tuple(p) for p in r["premises"]], "text": e["text"], "id": e["id"],
                    "round": e["round"]})
    return out


def head(r):
    p = oriented_schema(r).pattern
    return p[0] if isinstance(p, tuple) else p


# ------------------------------------------------------ logged strategies

def fire(t, order, rules, doms, pick):
    """(oriented result, rule index, swapped) of the rewrite at this node."""
    if isinstance(t, str) or t[0] not in OPS:
        return None, None, 0
    alts = [(t, 0)] + ([(swapped(t), 1)] if swapped(t) else [])
    best = (None, None, 0)
    for i in order:
        if head(rules[i]) != t[0]:
            continue
        sc = oriented_schema(rules[i])
        for u, f in alts:
            v, val = sc.use(u, doms)
            if v != FORCED or cost(val) >= cost(t):
                continue
            if pick == "first":
                return orient(val), i, f
            if best[0] is None or cost(val) < cost(best[0]):
                best = (val, i, f)
    return (None if best[0] is None else orient(best[0])), best[1], best[2]


def kids(t):
    h = t[0]
    first = 2 if h in ("idx", "call", "pycall", "pyidx") else 1
    return range(first, len(t))


def bu(t, path, log, order, rules, doms, pick):
    if isinstance(t, str):
        return t
    t = (t[0], *[t[i] if i not in kids(t) else bu(t[i], path + (i,), log, order, rules, doms, pick)
                 for i in range(1, len(t))])
    if t[0] in ("idx", "call", "pycall", "pyidx"):
        return t
    o = orient_node(t)
    if o != t:
        log.append((path, t, o, "orient", 0))
        t = o
    r, i, sw = fire(t, order, rules, doms, pick)
    if r is None:
        return t
    log.append((path, t, r, i, sw))
    return bu(r, path, log, order, rules, doms, pick)


def td(t, path, log, order, rules, doms, pick):
    if isinstance(t, str):
        return t
    r, i, sw = fire(t, order, rules, doms, pick)
    if r is not None:
        log.append((path, t, r, i, sw))
        return td(r, path, log, order, rules, doms, pick)
    t2 = (t[0], *[t[i] if i not in kids(t) else td(t[i], path + (i,), log, order, rules, doms, pick)
                  for i in range(1, len(t))])
    if t2[0] in ("idx", "call", "pycall", "pyidx"):
        return t2
    o = orient_node(t2)
    if o != t2:
        log.append((path, t2, o, "orient", 0))
        t2 = o
    if t2 != t:
        r, i, sw = fire(t2, order, rules, doms, pick)
        if r is not None:
            log.append((path, t2, r, i, sw))
            return td(r, path, log, order, rules, doms, pick)
    return t2


def strategies(n, seed=0, extra=0):
    """(name, direction, order, pick) over rule indices 0..n-1: the store's
    nine, plus EXTRA more shuffled orders (an appended method)."""
    rng = random.Random(seed)
    orders = [list(range(n)), list(reversed(range(n)))]
    for _ in range(2 + extra):
        o = list(range(n))
        rng.shuffle(o)
        orders.append(o)
    out = [("bu-best", "bu", list(range(n)), "best"), ("td-best", "td", list(range(n)), "best")]
    for k, o in enumerate(orders):
        out += [(f"bu-first-{k}", "bu", o, "first"), (f"td-first-{k}", "td", o, "first")]
    return out


def ops_in(t, acc):
    if isinstance(t, tuple):
        acc.add(t[0])
        for x in t[1:]:
            ops_in(x, acc)
    return acc


def route_of(src, doms, strat, rules, seen=None):
    """The route this strategy finds, or None. SEEN collects every operator
    of every term the strategy visited: the source's, and each step's
    result's (a step keeps every operator above it)."""
    name, d, order, pick = strat
    log = []
    f = bu if d == "bu" else td
    tgt = f(src, (), log, order, rules, doms, pick)
    if seen is not None:
        ops_in(src, seen)
        for p, b, a, i, sw in log:
            ops_in(a, seen)
    if cost(tgt) >= cost(src):
        return None
    cert = [[list(p), "orient" if i == "orient" else rules[i]["id"], sw] for p, b, a, i, sw in log]
    t0 = time.perf_counter()
    ok, why = check_derivation(src, tgt, log, rules, doms)
    ms = (time.perf_counter() - t0) * 1000
    if not ok:
        raise AssertionError(f"{name}: {why}")
    used = {i for *_, i, _ in log if i != "orient"}
    return {"kind": "derivation", "method": name, "target": sexpr(tgt),
            "cycles": cost(tgt), "steps": sum(1 for *_, i, _ in log if i != "orient"),
            "rules": len(used), "check_ms": round(ms, 1), "bytes": len(json.dumps(cert)),
            "trust": 0, "certificate": cert, "rule_ids": sorted(rules[i]["id"] for i in used)}


def whole_routes(src, tgt_s, doms):
    """The same equality proved whole: by normal form, and by the solver."""
    out = []
    tgt = parse(tgt_s)
    t0 = time.perf_counter()
    ka, kb = nfkey(src), nfkey(tgt)
    ms = (time.perf_counter() - t0) * 1000
    if ka is not None and ka == kb:
        out.append({"kind": "whole", "method": "normal form", "target": tgt_s, "cycles": cost(tgt), "steps": 0,
                    "rules": 0, "check_ms": round(ms, 1), "bytes": len(tgt_s) + len(sexpr(src)), "trust": 1})
    if not doms:      # the solver here sees 64-bit inputs only
        t0 = time.perf_counter()
        v = decide(sexpr(src), tgt_s, 20000)[0]
        ms = (time.perf_counter() - t0) * 1000
        if v == "equal":
            out.append({"kind": "whole", "method": "solver", "target": tgt_s, "cycles": cost(tgt), "steps": 0,
                        "rules": 0, "check_ms": round(ms, 1), "bytes": len(tgt_s) + len(sexpr(src)), "trust": 2})
    return out


# ------------------------------------------------------------- selection

def vec(r, axes=AXES):
    return tuple(r[a] for a in axes)


def frontier(routes, axes=AXES):
    """Every route no other route matches or beats on every axis and beats
    on one (check_ms is measured to 0.1 ms)."""
    def v(r):
        return tuple(r[a] for a in axes)
    out = []
    for r in routes:
        vr = v(r)
        if not any(all(x <= y for x, y in zip(v(o), vr)) and v(o) != vr for o in routes):
            if not any(v(o) == vr and o["target"] == r["target"] for o in out):
                out.append(r)
    return out


def by_weights(routes, w):
    return min(routes, key=lambda r: (sum(w[a] * r[a] for a in AXES), vec(r)))


def by_order(routes, order):
    return min(routes, key=lambda r: tuple(r[a] for a in order))


def by_bounds(routes, bounds, w):
    ok = [r for r in routes if all(r[a] <= b for a, b in bounds.items())]
    return by_weights(ok, w) if ok else None


def supported(fr, r, tries=400, rng=None):
    """Whether some positive weight vector selects r (sampled, with each
    axis also weighted alone)."""
    rng = rng or random.Random(0)
    for k in range(tries):
        if k < len(AXES):
            w = {a: (1.0 if a == AXES[k] else 1e-6) for a in AXES}
        else:
            w = {a: rng.random() ** 3 for a in AXES}
        if by_weights(fr, w) is r:
            return True
    return False


# ------------------------------------------------------------- the search

def search(eqs, rules, strats, active=None, seen=None):
    """Routes for each equality under the strategies, over the rules whose
    index is in ACTIVE (all when None); SEEN[k] gets the operators visited."""
    out = {}
    for k, (src, doms) in eqs.items():
        rs = []
        sk = set() if seen is None else seen.setdefault(k, set())
        for st in strats:
            name, d, order, pick = st
            o = [i for i in order if active is None or i in active]
            r = route_of(src, doms, (name, d, o, pick), rules, sk)
            if r is not None:
                rs.append(r)
        out[k] = rs
    return out


def key_of(r):
    return (r["kind"], r["method"], r["target"], json.dumps(r.get("certificate")))


def main(d, out_p):
    t0 = time.time()
    rules = load_rules(os.path.join(d, "store", "store.json"))
    rows = json.load(open(os.path.join(d, "store", "store_sealed.json")))["rewrites"]
    eqs = {row["site"]: (parse(row["before"]), {k: v for k, v in row.get("domains", {}).items() if v != "i64"})
           for row in rows}
    strats = strategies(len(rules))
    # cold: every rule, every strategy
    cold = search(eqs, rules, strats)
    for k, (src, doms) in eqs.items():
        for tgt in sorted({r["target"] for r in cold[k]}):
            cold[k] += whole_routes(src, tgt, doms)
    t_cold = time.time() - t0

    # retroactive: the rules of the corpus rounds first, then the rules
    # completion appended; only equalities the new rules can touch are
    # searched again, and their new routes join the old
    old = {i for i, r in enumerate(rules) if r["round"] <= 5}
    new = set(range(len(rules))) - old
    heads = {head(rules[i]) for i in new}
    t1 = time.time()
    # an appended rule can first fire only at a node an old run visited:
    # until it fires, a run with it is the old run
    seen = {}
    retro = search(eqs, rules, strats, active=old, seen=seen)
    touched = [k for k in eqs if seen[k] & heads]
    later = search({k: eqs[k] for k in touched}, rules, strats)
    oldonly = {k: list(v) for k, v in retro.items()}
    for k in touched:
        # append only: an old route stays a proof; a strategy that now
        # meets a new rule first may find another, which joins it
        have = {key_of(r) for r in retro[k]}
        retro[k] += [r for r in later[k] if key_of(r) not in have]
    for k, (src, doms) in eqs.items():
        for tgt in sorted({r["target"] for r in retro[k]}):
            retro[k] += whole_routes(src, tgt, doms)
    t_retro = time.time() - t1
    # retroactive == everything a cold search finds, plus the old routes
    def ders(rs):
        return {key_of(r) for r in rs if r["kind"] == "derivation"}
    same = all(ders(retro[k]) == ders(cold[k]) | ders(oldonly[k]) for k in eqs)
    # equalities whose best route under a default weighting improved once
    # the appended rules were searched retroactively
    # (measured time left out of this count, so it does not move with load)
    w0 = {"cycles": 1.0, "steps": 0.01, "rules": 0.01, "check_ms": 0.0, "bytes": 0.0001, "trust": 0.1}
    improved = 0
    for k in eqs:
        before = [r for r in retro[k] if not set(r.get("rule_ids", [])) & {rules[i]["id"] for i in new}]
        if before and cold[k] and vec(by_weights(cold[k], w0)) < vec(by_weights(before, w0)):
            improved += 1

    # The saved collection is the append-only one just gated above: cold
    # routes plus displaced old routes. Frontier, stats and output below
    # must all read it, never the cold-only search.
    cold = retro
    # selection: frontier, and every selection from the frontier equals the
    # same selection over all routes
    rng = random.Random(1)
    n_routes = sum(len(v) for v in cold.values())
    fronts = {k: frontier(v) for k, v in cold.items() if v}
    agree = checks = 0
    t2 = time.perf_counter()
    for _ in range(200):
        w = {a: rng.random() for a in AXES}
        order = list(AXES)
        rng.shuffle(order)
        for k, fr in fronts.items():
            checks += 2
            agree += vec(by_weights(fr, w)) == vec(by_weights(cold[k], w))
            agree += vec(by_order(fr, order)) == vec(by_order(cold[k], order))
    reselect_ms = (time.perf_counter() - t2) * 1000 / (200 * max(1, len(fronts)) * 2)
    unsupported = sum(1 for fr in fronts.values() for r in fr if not supported(fr, r))
    reached_other_ways = 0
    for fr in fronts.values():
        for r in fr:
            if supported(fr, r):
                continue
            if any(by_order(fr, list(o)) is r for o in itertools.permutations(AXES)):
                reached_other_ways += 1
    kinds = {}
    for v in cold.values():
        for r in v:
            kinds[r["method"] if r["kind"] == "whole" else "derivation"] = kinds.get(
                r["method"] if r["kind"] == "whole" else "derivation", 0) + 1
    res = {"equalities": len(eqs), "rules": len(rules), "strategies": len(strats),
           "routes": n_routes, "routes_by_kind": kinds,
           "distinct_targets": sum(len({r["target"] for r in v}) for v in cold.values()),
           "equalities_with_2plus_targets": sum(1 for v in cold.values() if len({r["target"] for r in v}) > 1),
           "frontier_routes": sum(len(f) for f in fronts.values()),
           "frontier_unsupported_by_weights": unsupported,
           "unsupported_reached_by_lexicographic": reached_other_ways,
           "reselection_agrees_with_full_search": f"{agree}/{checks}",
           "reselect_us_per_equality": round(reselect_ms * 1000, 2),
           "retroactive": {"rules_old": len(old), "rules_appended": len(new), "equalities_touched": len(touched),
                           "equal_to_cold": same, "best_route_improved": improved,
                           "cold_s": round(t_cold, 1), "retroactive_s": round(t_retro, 1)},
           "wall_s": round(time.time() - t0, 1)}
    json.dump({"stats": res, "routes": {k: [{a: r[a] for a in r if a != "certificate"} | (
        {"certificate": r["certificate"]} if r in fronts.get(k, []) and "certificate" in r else {})
        for r in v] for k, v in cold.items()}}, open(out_p, "w"), indent=1)
    print(json.dumps(res, indent=1))
    return 0 if same and agree == checks else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], sys.argv[2]))
