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

4. Overlaps the corpus never shows. At the fixpoint, completion runs once
   more from the rules alone: every pair of rules whose left sides unify
   at an operator node (a critical overlap) is instantiated where both
   fire, and an instance whose normal forms differ in cost becomes a step
   like any other. The same instances are normalized again under the
   completed store, and the count still diverging is recorded. This pass
   is bounded on purpose: run to its own fixpoint it does not terminate in
   any budget measured (a second pass over 470 rules found 62,729 overlaps
   and added 600 rules).

Matching treats commutative operators in one orientation, constants last;
a rule is tried on a node and on the node with its children swapped, and
every reorientation and every swap is a recorded step of the derivation,
so the certificate replays them.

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


def is_const(x):
    """A number, or a pattern's constant hole."""
    return isinstance(x, str) and (x.startswith("$") or x.lstrip("-").isdigit())


def orient_node(t):
    """Constants last in a commutative node: the one orientation both terms
    and rule patterns take, so a rule learned as (& ?0 $0) also meets
    (& 65535 h). Commutativity holds at every width, so this changes no
    value; it is part of rewriting, and replay.py applies it too."""
    if isinstance(t, tuple) and len(t) == 3 and t[0] in COMM and is_const(t[1]) and not is_const(t[2]):
        return (t[0], t[2], t[1])
    return t


def orient(t):
    if isinstance(t, str) or t[0] == "#lit":
        return t
    h, *k = t
    if h in ("idx", "call", "pycall", "pyidx"):
        return (h, k[0], *[orient(x) for x in k[1:]])
    return orient_node((h, *[orient(x) for x in k]))


def oriented_schema(r):
    sc = r.get("_schema")
    if sc is None:
        rr = dict(r)
        rr["lhs"] = orient(r["lhs"])
        sc = r["_schema"] = schema(rr)
    return sc


def swapped(t):
    """The other order of a commutative node whose children are both
    non-constant: orientation cannot fix that order, so a rule is also
    tried on the swap (recorded in the derivation as a flag)."""
    if len(t) == 3 and t[0] in COMM and t[1] != t[2] and not is_const(t[2]):
        return (t[0], t[2], t[1])
    return None


_INDEX = {}


def by_op(rules):
    """The rules of a list by the operator at the root of their (oriented)
    left side, in the list's order; cached per list (the cache holds the
    list, so its id is not reused)."""
    hit = _INDEX.get(id(rules))
    if hit is not None and hit[0] is rules and hit[1] == len(rules):
        return hit[2]
    idx = {}
    for i, r in enumerate(rules):
        idx.setdefault(oriented_schema(r).pattern[0], []).append((i, r))
    _INDEX[id(rules)] = (rules, len(rules), idx)
    return idx


def fire(t, rules, doms, pick):
    """The rewrite at this node: the first forced rule in the list's order
    (pick='first') or the cheapest forced one (pick='best'); only a strict
    cost decrease counts, so rewriting terminates. The node is matched as
    it is and, for a commutative node, swapped; the result is oriented."""
    if isinstance(t, str) or t[0] not in OPS:
        return None
    alts = [t] + ([swapped(t)] if swapped(t) else [])
    best = None
    for _, r in by_op(rules).get(t[0], ()):
        sc = oriented_schema(r)
        for u in alts:
            v, val = sc.use(u, doms)
            if v != FORCED or cost(val) >= cost(t):
                continue
            if pick == "first":
                return orient(val)
            if best is None or cost(val) < cost(best):
                best = val
    return None if best is None else orient(best)


def norm_bu(t, rules, doms, pick):
    """Children first, then this node, repeated while the node changes."""
    if isinstance(t, str):
        return t
    h, *k = t
    if h in ("idx", "call"):
        return (h, k[0], *[norm_bu(x, rules, doms, pick) for x in k[1:]])
    t = orient_node((h, *[norm_bu(x, rules, doms, pick) for x in k]))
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
    t2 = orient_node((h, *[norm_td(x, rules, doms, pick) for x in k]))
    if t2 != t:
        r = fire(t2, rules, doms, pick)
        if r is not None:
            return norm_td(r, rules, doms, pick)
    return t2


def fire_logged(t, rules, doms):
    """The cheapest forced rewrite here (oriented), the index of its rule,
    and whether the rule met the node swapped."""
    if isinstance(t, str) or t[0] not in OPS:
        return None, None, 0
    alts = [(t, 0)] + ([(swapped(t), 1)] if swapped(t) else [])
    best, which, sw = None, None, 0
    for i, r in by_op(rules).get(t[0], ()):
        sc = oriented_schema(r)
        for u, f in alts:
            v, val = sc.use(u, doms)
            if v == FORCED and cost(val) < cost(t):
                if best is None or cost(val) < cost(best):
                    best, which, sw = val, i, f
    return (None if best is None else orient(best)), which, sw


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
    o = orient_node(t)
    if o != t:
        log.append((path, t, o, "orient", 0))
        t = o
    r, i, sw = fire_logged(t, rules, doms)
    if r is None:
        return t, log
    log.append((path, t, r, i, sw))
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
    for path, before, after, i, sw in log:
        if at(cur, path) != before:
            return False, "subterm not at its path"
        if i == "orient":
            if orient_node(before) == before or after != orient_node(before):
                return False, "not an orientation"
        else:
            u = swapped(before) if sw else before
            if u is None:
                return False, "no swap here"
            v, val = oriented_schema(rules[i]).use(u, doms)
            if v != FORCED or orient(val) != after or cost(val) >= cost(before):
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


def _walk(x, s):
    while isinstance(x, str) and x in s:
        x = s[x]
    return x


def _occurs(v, t, s):
    t = _walk(t, s)
    if t == v:
        return True
    return isinstance(t, tuple) and any(_occurs(v, x, s) for x in t[1:])


def unify(a, b, s):
    """Most general unifier of two left sides: ?n holes take any term, $n
    holes only a constant or another constant hole."""
    a, b = _walk(a, s), _walk(b, s)
    if a == b:
        return s
    for x, y in ((a, b), (b, a)):
        if isinstance(x, str) and x.startswith("?"):
            return None if _occurs(x, y, s) else {**s, x: y}
    for x, y in ((a, b), (b, a)):
        if isinstance(x, str) and x.startswith("$"):
            return {**s, x: y} if is_const(y) else None
    if isinstance(a, str) or isinstance(b, str) or a[0] != b[0] or len(a) != len(b):
        return None
    for x, y in zip(a[1:], b[1:]):
        s = unify(x, y, s)
        if s is None:
            return None
    return s


def _apply(t, s):
    t = _walk(t, s)
    if isinstance(t, str):
        return t
    return (t[0], *[_apply(x, s) for x in t[1:]])


def _rename(t, tag):
    if isinstance(t, str):
        return t[0] + tag + t[1:] if t[:1] in ("?", "$") else t
    return (t[0], *[_rename(x, tag) for x in t[1:]])


def _positions(t, path=()):
    if isinstance(t, tuple) and t[0] != "#lit":
        yield path, t
        for i, x in enumerate(t[1:]):
            yield from _positions(x, path + (i + 1,))


def _holes(t, out):
    if isinstance(t, str):
        if t[:1] in ("?", "$") and t not in out:
            out.append(t)
    else:
        for x in t[1:]:
            _holes(x, out)
    return out


def diverging(items, strats):
    """How many items reach normal forms of different cost."""
    return sum(len({cost(x) for x in normal_forms(t, d, strats).values()}) > 1 for _, (t, d) in items)


CP_CONSTS = ["1", "2", "3", "4", "5", "7", "8", "15", "16", "24", "31", "32", "63", "64",
             "255", "256", "65535", "2147483648", "4294967295", "-1"]
CP_DOMS = ({}, "u32", "u16")


def critical_probes(rules, tries=120, keep=2, seed=0):
    """Completion from the rules alone, reading no data: for every rule r2
    whose left side unifies with an operator node of rule r1's left side
    (a critical overlap), concrete instances of the overlap where both
    rules fire. Their normal forms under the strategies are compared like
    any component's, so a pair of rules that blocks each other is found
    whether or not the corpus ever shows it."""
    rng = random.Random(seed)
    lhs = [orient(tuple(r["lhs"])) for r in rules]
    probes, seen, overlaps = [], set(), 0
    for i, l1 in enumerate(lhs):
        sc1 = oriented_schema(rules[i])
        for j, l2 in enumerate(lhs):
            l2r = _rename(l2, "b")
            sc2 = oriented_schema(rules[j])
            for path, sub in _positions(l1):
                if i == j and not path:
                    continue
                u = unify(sub, l2r, {})
                if u is None:
                    continue
                o = _apply(l1, u)
                hs = _holes(o, [])
                cs = [h for h in hs if h.startswith("$")]
                names = {h: f"x{k}" for k, h in enumerate(h for h in hs if h.startswith("?"))}
                overlaps += 1
                got = 0
                for dk in CP_DOMS:
                    doms = {} if dk == {} else {v: dk for v in names.values()}
                    for _ in range(tries):
                        m = dict(names)
                        m.update({h: rng.choice(CP_CONSTS) for h in cs})
                        t0 = _apply(o, m)
                        t = orient(t0)
                        if canon(t) in seen:
                            continue
                        v1, _ = sc1.use(t, doms)
                        if v1 != FORCED:
                            continue
                        v2, _ = sc2.use(orient(at(t0, path)), doms)
                        if v2 != FORCED:
                            continue
                        seen.add(canon(t))
                        probes.append((f"overlap:{rule_id(rules[i])}@{list(path)}+{rule_id(rules[j])}", (t, doms)))
                        got += 1
                        if got >= keep:
                            break
                    if got >= keep:
                        break
    return probes, overlaps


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


def _ckpt_key(argv):
    """Everything a checkpoint depends on: this directory's code, the
    arguments, and the bytes of every input file named in them."""
    h = hashlib.sha256()
    for f in sorted(os.listdir(HERE)):
        if f.endswith(".py"):
            h.update(f.encode() + open(os.path.join(HERE, f), "rb").read())
    for a in argv:
        h.update(a.encode() + b"\0")
        if os.path.isfile(a):
            h.update(open(a, "rb").read())
        elif os.path.isdir(a):
            # a corpus root: every source file under it, by path, size and
            # time, as units.collect_cached keys its cache
            for dp, dn, fn in os.walk(a):
                dn[:] = sorted(x for x in dn if not x.startswith("."))
                for f in sorted(fn):
                    if f.endswith((".id", ".c", ".h", ".py")):
                        st = os.stat(os.path.join(dp, f))
                        h.update(f"{dp}/{f}:{st.st_size}:{st.st_mtime_ns}".encode())
    return h.hexdigest()


def _ckpt_load(path, key):
    # a pickle runs code when loaded: only read one this user owns that
    # nobody else can write, and only if it was made from the same inputs
    import pickle
    try:
        st = os.stat(path)
        if st.st_uid != os.getuid() or st.st_mode & 0o022:
            return None
        with open(path, "rb") as f:
            s = pickle.load(f)
        return s if s.get("key") == key else None
    except Exception:  # missing, torn or stale: start over
        return None


def _ckpt_save(path, state):
    import pickle
    import tempfile
    # a rule caches its schema (closures) under "_" keys: dropped here and
    # rebuilt on first use after a resume
    state = dict(state, store={k: {a: b for a, b in r.items() if not a.startswith("_")}
                               for k, r in state["store"].items()})
    tmp = None
    try:
        fd, tmp = tempfile.mkstemp(dir=os.path.dirname(path), suffix=".tmp")
        with os.fdopen(fd, "wb") as f:
            pickle.dump(state, f)
        os.chmod(tmp, 0o600)
        os.replace(tmp, path)
    except Exception as e:  # a checkpoint is a convenience, never a failure
        print(json.dumps({"checkpoint_not_saved": repr(e)[:200]}), flush=True, file=sys.stderr)
        if tmp and os.path.exists(tmp):
            os.unlink(tmp)


def main():
    args = sys.argv[1:]
    ckey = _ckpt_key(args)
    unk = None
    if "--" in args:
        i = args.index("--")
        args, unk = args[:i], (args[i + 1] if i + 1 < len(args) else None)
    disc = None
    if "--discovered" in args:
        i = args.index("--discovered")
        if i + 1 >= len(args):
            sys.exit("--discovered needs a file")
        disc = args[i + 1]
        args = args[:i] + args[i + 2:]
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

    # growth can take hours; each finished stage is kept so a killed run
    # resumes where it stopped instead of starting over (same inputs only)
    ckpt = os.path.join(out_dir, "store.ckpt")
    st = _ckpt_load(ckpt, ckey)
    resumed = st["stage"] if st else None
    if st:
        store, entries, rounds = st["store"], st["entries"], st["rounds"]
        disc_ids, sealed_before = st["disc_ids"], st["sealed_before"]
        print(json.dumps({"resumed_after": resumed}), flush=True)
    else:
        store, entries, rounds, disc_ids, sealed_before = _stage0(steps0, held, disc, t0)
        _ckpt_save(ckpt, {"key": ckey, "stage": 0, "store": store, "entries": entries, "rounds": rounds,
                          "disc_ids": disc_ids, "sealed_before": sealed_before})
    done = st["stage"] if st else 0

    def save(stage, **kw):
        _ckpt_save(ckpt, dict({"key": ckey, "stage": stage, "store": store, "entries": entries,
                               "rounds": rounds, "disc_ids": disc_ids, "sealed_before": sealed_before}, **kw))

    for rnd in range(1, MAX_ROUNDS + 1):
        if done == "grown" or done == "completed" or (isinstance(done, int) and rnd <= done):
            continue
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
            save("grown")
            break
        save(rnd)

    if done == "completed":
        completion = st["completion"]
    else:
        completion = _complete(store, entries)
        save("completed", completion=completion)
    print(json.dumps({"completion": completion}), flush=True)
    return _finish(store, entries, rounds, disc_ids, sealed_before, completion, held, unk, out_dir, t0, resumed)


def _stage0(steps0, held, disc, t0):
    rules, ngroups, failed = learn(steps0)
    store = {rule_key(r): r for r in rules}
    entries = [term_entry(r, 0, "enumeration steps") for r in rules]
    rounds = [{"round": 0, "source": "enumeration steps", "steps": len(steps0), "groups": ngroups,
               "rules_added": len(rules), "rules_total": len(store), "seconds": round(time.time() - t0, 1)}]
    rules0 = list(rules)
    sealed_before = measure(held, rules0, strategies(rules0))

    # rules nobody wrote: discover.py's proved equalities that gcc and clang
    # both compile worse, generalized over their constants by the same
    # learner and proved again with their premises at 64 bits. They read
    # nothing of either half, so they join the store before growth.
    disc_ids = set()
    if disc:
        D = json.load(open(disc))
        dsteps0 = [{"a": parse(r["lhs"]), "b": parse(r["rhs"]), "doms": {}, "site": f"discovered:{i}"}
                   for i, r in enumerate(D["misses"])]
        t1 = time.time()
        new, g, f = learn(dsteps0)
        added = 0
        for r in new:
            if rule_key(r) not in store:
                store[rule_key(r)] = r
                entries.append(term_entry(r, 0, "compiler-miss discovery"))
                disc_ids.add(rule_id(r))
                added += 1
        rounds.append({"round": 0, "source": "compiler-miss discovery", "steps": len(dsteps0), "groups": g,
                       "rules_added": added, "rules_total": len(store), "seconds": round(time.time() - t1, 1),
                       "discovery": D["stats"]})

    return store, entries, rounds, disc_ids, sealed_before


def _complete(store, entries):
    # completion from the rules alone, once, on the store at its corpus
    # fixpoint: every critical overlap of its rules, instantiated where both
    # rules fire; overlaps whose normal forms differ in cost become steps.
    # The same probes are then normalized again under the completed store,
    # so the record shows how many of the base rules' overlaps still block.
    t1 = time.time()
    base = list(store.values())
    strats = strategies(base, seed=0)
    probes, noverlap = critical_probes(base, seed=0)
    osteps, _ = divergence_steps(probes, strats, cap=2000)
    nodiv = diverging(probes, strats)
    cadded = 0
    if osteps:
        new, g, f = learn(osteps)
        for r in new:
            if rule_key(r) not in store:
                store[rule_key(r)] = r
                entries.append(term_entry(r, MAX_ROUNDS + 1, "rule overlaps"))
                cadded += 1
    after = list(store.values())
    completion = {"rules_before": len(base), "rule_overlaps": noverlap, "overlap_probes": len(probes),
                  "diverging_before": nodiv, "overlap_steps": len(osteps), "rules_added": cadded,
                  "rules_after": len(after),
                  "diverging_after": diverging(probes, strategies(after, seed=0)) if cadded else nodiv,
                  "seconds": round(time.time() - t1, 1)}

    return completion


def _finish(store, entries, rounds, disc_ids, sealed_before, completion, held, unk, out_dir, t0, resumed):
    final = list(store.values())
    strats = strategies(final, seed=99)
    sealed_after = measure(held, final, strats)

    # every rewritten sealed component, proved whole against its original
    # every rewritten sealed component, proved whole against its original:
    # first by its own derivation, replayed rule by rule; then, as a second
    # and independent check, by the normal form or the solver on the whole
    checked = {"rewritten": 0, "derivation_replayed": 0, "derivation_steps": 0, "orientation_steps": 0, "whole_nf": 0,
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
                checked["derivation_steps"] += sum(1 for st in log if st[3] != "orient")
                checked["orientation_steps"] += sum(1 for st in log if st[3] == "orient")
                c_after += cost(x)
                # the certificate: each step is a path and a rule id; a
                # replayer recomputes the subterm and the rule's forced value
                rows.append({"site": site, "cycles": [cost(t), cost(x)], "before": sexpr(t), "after": sexpr(x),
                             "domains": d, "derivation": [[list(p), "orient" if i == "orient" else rule_id(final[i]), sw]
                                            for p, b, a, i, sw in log],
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
    res = {"rounds": rounds, "completion": completion, "families": fams,
           "sealed_store_round0": sealed_before, "sealed_store_final": sealed_after,
           "sealed_final_checked": checked, "sealed_final_cycles_checked": c_after,
           "sealed_rules_then_enumeration": {"cycles_after": c_rs, "seconds": round(rs_s, 1), "whole_checks": rs_chk},
           "loop_matching_feedback": feed,
           "discovered_rules_on_sealed": {
               "rules": len(disc_ids),
               "rewrites_using_one": sum(1 for r in rows if any(st[1] in disc_ids for st in r["derivation"])),
               "steps": sum(1 for r in rows for st in r["derivation"] if st[1] in disc_ids),
               "rules_that_fired": len({st[1] for r in rows for st in r["derivation"] if st[1] in disc_ids})},
           "wall_s": round(time.time() - t0, 1), "resumed_after_stage": resumed}
    json.dump(res, open(os.path.join(out_dir, "store_run.json"), "w"), indent=1)
    json.dump({"entries": entries}, open(os.path.join(out_dir, "store.json"), "w"), indent=1, default=str)
    json.dump({"rewrites": rows}, open(os.path.join(out_dir, "store_sealed.json"), "w"), indent=1)
    print(json.dumps(res, indent=1))


if __name__ == "__main__":
    main()
