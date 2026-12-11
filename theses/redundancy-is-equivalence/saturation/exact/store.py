"""One rule store for every family of equality the graph proves, grown from
its own proved results until nothing new can be learned.

rules.py learns rewrite rules once, from the steps enumeration found. That
leaves three gaps this module closes:

1. Separate stores. Term rules (rules.py), the 188 unit equalities of
   loops.py and the Lean-checked instruction rules of ../../composition
   each lived apart. Here they are one store: every entry carries its
   family, its left and right sides, its premises, its proof (solver,
   normal form or a named Lean theorem with the file's hash) and where it
   came from (which round, which source). Term and instruction rules are
   used through the same forcing contract (forcing.py); unit equalities
   are ground facts.

2. Order dependence. A rule set can rewrite one term to different normal
   forms depending on which rule fires first: two rules overlap and each
   blocks the other. The store finds every such divergence on its own
   learning half by normalizing each component under several strategies
   (bottom-up and top-down, first applicable rule in several orders, and
   cheapest applicable rule), shrinks each divergence to the smallest
   subterm where it starts, and turns the two normal forms into a new
   step: the costlier one rewrites to the cheaper. That is completion in
   the Knuth-Bendix sense, driven by the instances the corpus contains,
   oriented by cost so that every rule still strictly lowers cost (and
   rewriting still terminates).

3. Learning once. After completion the store rewrites its learning half,
   lets enumeration search only what the rules leave, and learns again
   from what that search proves. Each round's candidates go through the
   same fitting and the same proof as rules.py (64-bit bit-vectors, every
   value that meets the premises), so a learned rule is never a sample.
   Rounds stop when a round adds no rule: the store is at its fixpoint.

Measured on the sealed half, which no round reads: cycles under the store
before and after growing it, how many components still reach normal
forms of different cost under different strategies (order dependence),
whole-component proofs of every rewrite, and the store fed back into loop
matching: component pairs the matcher could not prove, retried after the
store normalizes both sides.

Usage: python3 store.py SYNTH.json OUT_DIR IDOL_LIB ROOT ... [-- UNKNOWN.jsonl]
"""

import hashlib
import json
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from bv import parse  # noqa: E402
from forcing import FORCED  # noqa: E402
from loops import exact, free  # noqa: E402
from rules import learn, schema, sealed  # noqa: E402
from synth import COMM, OPS, Synth, concrete, cost, masked_inputs, subterms  # noqa: E402
from units import collect_cached, sexpr  # noqa: E402

MAX_ROUNDS = 5


# ---------------------------------------------------------------- applying


def canon(t):
    """Commutative children in a fixed order, so two normal forms that
    differ only by argument order count as one."""
    if isinstance(t, str):
        return t
    k = [canon(x) for x in t[1:]]
    if t[0] in COMM and len(k) == 2:
        k.sort(key=sexpr)
    return (t[0], *k)


def fire(t, rules, doms, pick):
    """The rewrite at this node: the first forced rule in the list's order
    (pick='first') or the cheapest forced one (pick='best'); only a strict
    cost decrease counts, so rewriting terminates."""
    if isinstance(t, str) or t[0] not in OPS:
        return None
    best = None
    for r in rules:
        sc = r.get("_schema")
        if sc is None:
            sc = r["_schema"] = schema(r)
        if sc.pattern[0] != t[0]:
            continue
        v, val = sc.use(t, doms)
        if v != FORCED or cost(val) >= cost(t):
            continue
        if pick == "first":
            return val
        if best is None or cost(val) < cost(best):
            best = val
    return best


def norm_bu(t, rules, doms, pick):
    """Children first, then this node, repeated while the node changes."""
    if isinstance(t, str):
        return t
    h, *k = t
    if h in ("idx", "call"):
        return (h, k[0], *[norm_bu(x, rules, doms, pick) for x in k[1:]])
    t = (h, *[norm_bu(x, rules, doms, pick) for x in k])
    r = fire(t, rules, doms, pick)
    return t if r is None else norm_bu(r, rules, doms, pick)


def norm_td(t, rules, doms, pick):
    """This node first, then children, then this node again if they changed."""
    if isinstance(t, str):
        return t
    r = fire(t, rules, doms, pick)
    if r is not None:
        return norm_td(r, rules, doms, pick)
    h, *k = t
    if h in ("idx", "call"):
        return (h, k[0], *[norm_td(x, rules, doms, pick) for x in k[1:]])
    t2 = (h, *[norm_td(x, rules, doms, pick) for x in k])
    if t2 != t:
        r = fire(t2, rules, doms, pick)
        if r is not None:
            return norm_td(r, rules, doms, pick)
    return t2


def fire_logged(t, rules, doms):
    """The cheapest forced rewrite here and the index of its rule."""
    if isinstance(t, str) or t[0] not in OPS:
        return None, None
    best, which = None, None
    for i, r in enumerate(rules):
        sc = r.get("_schema")
        if sc is None:
            sc = r["_schema"] = schema(r)
        if sc.pattern[0] != t[0]:
            continue
        v, val = sc.use(t, doms)
        if v == FORCED and cost(val) < cost(t) and (best is None or cost(val) < cost(best)):
            best, which = val, i
    return best, which


def derive(t, rules, doms, path=(), log=None):
    """norm_bu(best) that also writes its derivation: every step as (path
    in the current term, subterm before, subterm after, rule index)."""
    log = [] if log is None else log
    if isinstance(t, str):
        return t, log
    h, *k = t
    if h in ("idx", "call"):
        kids = [k[0]] + [derive(x, rules, doms, path + (i + 2,), log)[0] for i, x in enumerate(k[1:])]
        return (h, *kids), log
    t = (h, *[derive(x, rules, doms, path + (i + 1,), log)[0] for i, x in enumerate(k)])
    r, i = fire_logged(t, rules, doms)
    if r is None:
        return t, log
    log.append((path, t, r, i))
    return derive(r, rules, doms, path, log)


def at(t, path):
    for i in path:
        t = t[i]
    return t


def put(t, path, x):
    if not path:
        return x
    i = path[0]
    return t[:i] + (put(t[i], path[1:], x),) + t[i + 1:]


def check_derivation(t, final, log, rules, doms):
    """Replay a derivation with nothing but the rules' schemas: every step's
    subterm is where the log says, the rule's premises hold for that exact
    instance and its forced value is the step's result, and the last term
    is the claimed one. Each rule is proved for every value that meets its
    premises, so a replayed derivation is a proof of t = final."""
    cur = t
    for path, before, after, i in log:
        if at(cur, path) != before:
            return False, "subterm not at its path"
        v, val = schema(rules[i]).use(before, doms)
        if v != FORCED or val != after:
            return False, f"rule {i} does not force this step"
        cur = put(cur, path, after)
    return cur == final, "replayed" if cur == final else "final term differs"


def strategies(rules, seed=0):
    """Several orders of rewriting: every one is sound, and a confluent
    store gives the same normal cost under all of them."""
    rng = random.Random(seed)
    orders = [list(rules), list(reversed(rules))]
    for _ in range(2):
        o = list(rules)
        rng.shuffle(o)
        orders.append(o)
    out = [("bu-best", lambda t, d: norm_bu(t, rules, d, "best"))]
    for i, o in enumerate(orders):
        out.append((f"bu-first-{i}", lambda t, d, o=o: norm_bu(t, o, d, "first")))
        out.append((f"td-first-{i}", lambda t, d, o=o: norm_td(t, o, d, "first")))
    return out


def normal_forms(t, doms, strats):
    return {name: canon(f(t, doms)) for name, f in strats}


def localize(t, doms, strats):
    """The smallest subterm whose normal forms differ in cost, with them."""
    best = None
    for s in sorted(subterms(t, set()), key=lambda x: cost(x)):
        if isinstance(s, str) or s[0] not in OPS:
            continue
        nfs = normal_forms(s, doms, strats)
        if len({cost(x) for x in nfs.values()}) > 1:
            best = (s, nfs)
            break
    return best


# ---------------------------------------------------------------- the store


def rule_key(r):
    return r["text"]


def rule_id(r):
    return "t_" + hashlib.sha256(r["text"].encode()).hexdigest()[:12]


def term_entry(r, rnd, origin):
    return {"family": "term", "id": rule_id(r),
            "text": r["text"], "premises": r["premises"], "instances": r["instances"],
            "rule": {"lhs": r["lhs"], "rhs": r["rhs"], "choice": r["choice"], "premises": r["premises"]},
            "proof": {"kind": "bv64", "scope": "every value meeting the premises"},
            "origin": origin, "round": rnd}


def pc_entries(comp_dir):
    """The composition engine's learned instruction rules, each a Lean
    theorem; the entry names the theorem and the file's hash."""
    d = os.path.join(comp_dir, "results")
    dj = os.path.join(d, "discover.json")
    lf = os.path.join(d, "Learned.lean")
    if not (os.path.exists(dj) and os.path.exists(lf)):
        return []
    D = json.load(open(dj))
    h = hashlib.sha256(open(lf, "rb").read()).hexdigest()
    out = []
    for r in D.get("learning", {}).get("rules", []):
        name = r["name"]
        out.append({"family": "pc", "id": name, "new": r.get("new"), "old_path": r.get("old_path"),
                    "instances": r.get("instances"),
                    "proof": {"kind": "lean", "theorem": name, "file": "composition/results/Learned.lean",
                              "sha256": h},
                    "origin": "composition/learn.py", "round": 0})
    return out


def unit_entries(loops_json):
    if not os.path.exists(loops_json):
        return []
    L = json.load(open(loops_json))
    return [{"family": "unit", "id": f"u{i}", "a": m["a"], "b": m["b"], "level": m["level"],
             "whole_state": m["whole_state"], "proof": {"kind": "per component", "components": m["proofs"]},
             "precondition": m["precondition"], "origin": "loops.py", "round": 0}
            for i, m in enumerate(L["matches"])]


def whole_ok(t, x, d):
    dd = {v: d.get(v, "i64") for v in free(t)}
    how = exact(masked_inputs(t, dd), masked_inputs(x, dd), 20000)
    return how in ("nf", "solver") and concrete(masked_inputs(t, dd), masked_inputs(x, dd), dd), how


# ---------------------------------------------------------------- growing


def divergence_steps(items, strats, cap=400):
    """Steps from every learning component whose normal forms differ in
    cost: on the smallest such subterm, each costlier normal form
    rewrites to the cheapest."""
    steps, n = [], 0
    for site, (t, d) in items:
        nfs = normal_forms(t, d, strats)
        if len({cost(x) for x in nfs.values()}) <= 1:
            continue
        n += 1
        loc = localize(t, d, strats)
        if loc is None:
            continue
        s, lnfs = loc
        cheap = min(lnfs.values(), key=lambda x: (cost(x), sexpr(x)))
        for x in set(lnfs.values()):
            if cost(x) > cost(cheap):
                steps.append({"a": x, "b": cheap, "doms": d, "site": site})
        if len(steps) >= cap:
            break
    return steps, n


def residual_steps(items, rules):
    """Enumeration on what the store leaves: every step it proves."""
    sy = Synth()
    pre = [(site, norm_bu(t, rules, d, "best"), d) for site, (t, d) in items]
    jobs = []
    for _, t, d in pre:
        jobs += [(x, d) for x in subterms(t, set())]
    sy.prepare(jobs)
    steps = []
    for site, t, d in pre:
        lg = []
        sy.rewrite(t, d, lg)
        for st in lg:
            if st.get("proof") in ("nf", "solver"):
                steps.append({"a": parse(st["from"]), "b": parse(st["to"]), "doms": d, "site": site})
    return steps


def measure(items, rules, strats):
    c0 = c_best = 0
    split = 0
    for _, (t, d) in items:
        c0 += cost(t)
        nfs = normal_forms(t, d, strats)
        cs = {cost(x) for x in nfs.values()}
        split += len(cs) > 1
        c_best += min(cost(nfs["bu-best"]), cost(t))
    return {"components": len(items), "cycles_before": c0, "cycles_bu_best": c_best,
            "order_dependent_components": split}


def main():
    args = sys.argv[1:]
    unk = None
    if "--" in args:
        i = args.index("--")
        args, unk = args[:i], (args[i + 1] if i + 1 < len(args) else None)
    synth_p, out_dir, idol = args[:3]
    roots = args[3:]
    os.makedirs(out_dir, exist_ok=True)
    S = json.load(open(synth_p))
    t0 = time.time()
    units, _ = collect_cached(idol, roots, [])
    comp = {}
    for u in units:
        if u.lang == "py":
            continue
        doms = dict(u.types) if u.lang == "c" else {}
        for name, t in u.comps.items():
            if not isinstance(t, str):
                comp[f"{u.lang} {u.site}:{name}"] = (t, doms)
    learning = sorted((s, v) for s, v in comp.items() if not sealed(s))
    held = sorted((s, v) for s, v in comp.items() if sealed(s))
    steps0 = []
    for r in S["rewrites"]:
        if sealed(r["site"]):
            continue
        d = comp.get(r["site"], (None, {}))[1]
        for st in r["steps"]:
            if st.get("proof") in ("nf", "solver"):
                steps0.append({"a": parse(st["from"]), "b": parse(st["to"]), "doms": d, "site": r["site"]})

    rules, ngroups, failed = learn(steps0)
    store = {rule_key(r): r for r in rules}
    entries = [term_entry(r, 0, "enumeration steps") for r in rules]
    rounds = [{"round": 0, "source": "enumeration steps", "steps": len(steps0), "groups": ngroups,
               "rules_added": len(rules), "rules_total": len(store), "seconds": round(time.time() - t0, 1)}]
    rules0 = list(rules)
    sealed_before = measure(held, rules0, strategies(rules0))

    for rnd in range(1, MAX_ROUNDS + 1):
        t1 = time.time()
        cur = list(store.values())
        strats = strategies(cur, seed=rnd)
        dsteps, ndiv = divergence_steps(learning, strats)
        rsteps = residual_steps(learning, cur)
        added = []
        for src, sts in (("divergence", dsteps), ("residual search", rsteps)):
            if not sts:
                continue
            new, g, f = learn(sts)
            for r in new:
                if rule_key(r) not in store:
                    store[rule_key(r)] = r
                    added.append(r)
                    entries.append(term_entry(r, rnd, src))
        rounds.append({"round": rnd, "order_dependent_learning_components": ndiv,
                       "divergence_steps": len(dsteps), "residual_steps": len(rsteps),
                       "rules_added": len(added), "rules_total": len(store),
                       "added_from": {s: sum(1 for e in entries if e["round"] == rnd and e["origin"] == s)
                                      for s in ("divergence", "residual search")},
                       "seconds": round(time.time() - t1, 1)})
        print(json.dumps(rounds[-1]), flush=True)
        if not added:
            break

    final = list(store.values())
    strats = strategies(final, seed=99)
    sealed_after = measure(held, final, strats)

    # every rewritten sealed component, proved whole against its original
    # every rewritten sealed component, proved whole against its original:
    # first by its own derivation, replayed rule by rule; then, as a second
    # and independent check, by the normal form or the solver on the whole
    checked = {"rewritten": 0, "derivation_replayed": 0, "derivation_steps": 0, "whole_nf": 0,
               "whole_solver": 0, "whole_undecided": 0, "whole_differ": 0, "random_disagree": 0, "rejected": 0}
    c_after = 0
    rows = []
    for site, (t, d) in held:
        x, log = derive(t, final, d)
        if cost(x) < cost(t):
            okd, why = check_derivation(t, x, log, final, d)
            dd = {v: d.get(v, "i64") for v in free(t)}
            agree = concrete(masked_inputs(t, dd), masked_inputs(x, dd), dd)
            how = exact(masked_inputs(t, dd), masked_inputs(x, dd), 20000)
            checked["whole_" + {"nf": "nf", "solver": "solver", "differ": "differ"}.get(how, "undecided")] += 1
            checked["random_disagree"] += not agree
            if okd and agree and how != "differ":
                checked["rewritten"] += 1
                checked["derivation_replayed"] += 1
                checked["derivation_steps"] += len(log)
                c_after += cost(x)
                # the certificate: each step is a path and a rule id; a
                # replayer recomputes the subterm and the rule's forced value
                rows.append({"site": site, "cycles": [cost(t), cost(x)], "before": sexpr(t), "after": sexpr(x),
                             "domains": d, "derivation": [[list(p), rule_id(final[i])] for p, b, a, i in log],
                             "whole_proof": how})
                continue
            checked["rejected"] += 1
        c_after += cost(t)

    # rules then enumeration on the sealed half, every output checked whole
    t2 = time.time()
    sy = Synth()
    pre = [(t, norm_bu(t, final, d, "best"), d) for _, (t, d) in held]
    jobs = []
    for _, x, d in pre:
        jobs += [(y, d) for y in subterms(x, set())]
    sy.prepare(jobs)
    c_rs, rs_chk = 0, {"checked": 0, "rejected": 0}
    for t, x, d in pre:
        y = sy.rewrite(x, d, [])
        if cost(y) < cost(t):
            # the search's part is checked against the store's output; the
            # store's part is the replayed derivation above
            rs_chk["checked"] += 1
            if y != x:
                ok, _ = whole_ok(x, y, d)
                if not ok:
                    rs_chk["rejected"] += 1
                    y = x
            if y == x and x != t:
                _, log = derive(t, final, d)
                if not check_derivation(t, x, log, final, d)[0]:
                    y = t
        c_rs += min(cost(t), cost(y))
    rs_s = time.time() - t2

    # the store fed back into loop matching
    feed = None
    if unk and os.path.exists(unk):
        feed = {"pairs": 0, "proved_after_store": 0, "differ_after_store": 0, "still_unknown": 0, "examples": []}
        for line in open(unk):
            a, b = (parse(x) for x in json.loads(line))
            feed["pairs"] += 1
            na, nb = norm_bu(a, final, {}, "best"), norm_bu(b, final, {}, "best")
            if (na, nb) == (a, b):
                feed["still_unknown"] += 1
                continue
            how = exact(na, nb)
            if how in ("nf", "solver"):
                feed["proved_after_store"] += 1
                if len(feed["examples"]) < 5:
                    feed["examples"].append({"a": sexpr(a)[:200], "b": sexpr(b)[:200], "proof": how})
            elif how == "differ":
                feed["differ_after_store"] += 1
            else:
                feed["still_unknown"] += 1

    comp_dir = os.path.normpath(os.path.join(HERE, "..", "..", "composition"))
    entries += pc_entries(comp_dir)
    entries += unit_entries(os.path.join(HERE, "..", "results", "loops", "loops.json"))
    fams = {}
    for e in entries:
        fams[e["family"]] = fams.get(e["family"], 0) + 1
    res = {"rounds": rounds, "families": fams,
           "sealed_store_round0": sealed_before, "sealed_store_final": sealed_after,
           "sealed_final_checked": checked, "sealed_final_cycles_checked": c_after,
           "sealed_rules_then_enumeration": {"cycles_after": c_rs, "seconds": round(rs_s, 1), "whole_checks": rs_chk},
           "loop_matching_feedback": feed, "wall_s": round(time.time() - t0, 1)}
    json.dump(res, open(os.path.join(out_dir, "store_run.json"), "w"), indent=1)
    json.dump({"entries": entries}, open(os.path.join(out_dir, "store.json"), "w"), indent=1, default=str)
    json.dump({"rewrites": rows}, open(os.path.join(out_dir, "store_sealed.json"), "w"), indent=1)
    print(json.dumps(res, indent=1))


if __name__ == "__main__":
    main()
