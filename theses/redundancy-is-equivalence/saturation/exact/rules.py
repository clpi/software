"""Rules learned from proven rewrites: proved once, applied without search.

synth.py finds a cheaper term by enumerating every term of at most three
operators over a subterm's inputs, then proves the one it picks. Every
such find is one instance; enumeration has to be paid again at every new
subterm. This module turns the instances into rules and replaces the
search with direct execution where a rule's premises force the answer:

1. Each proven step `from -> to` is generalized: the largest pieces that
   appear unchanged on both sides become holes, numeric constants become
   parameters. Steps with the same shape form a group.
2. Each constant on the right is fitted as a function of the parameters
   on the left (itself, minus one, its base-2 log, ...) that holds for
   every instance in the group.
3. Premises are chosen from facts every instance satisfies: about a
   parameter (a power of two, positive, below 64) or about a hole's value
   range (the typed coordinate: below 2^8, 2^16, 2^32, 2^63, non-negative),
   the weakest set first.
4. The rule is proved once, for every value of every hole and parameter
   that satisfies the premises, in 64-bit bit-vector logic. A rule that
   proves under no premise set is dropped.

Applying a rule is a match plus a check of its premises on that exact
instance (parameter values, and the range analysis for holes). There is
no enumeration and no cached verdict: a premise that cannot be shown for
the instance means the rule does not fire, and the subterm is left to
general search. Each rewritten component is also proved again whole and
checked on random points, as synth.py does.

Held-out protocol: files are split by a hash of their path. Rules are
learned only from steps found in the learning half and applied to the
sealed half, where they are compared with enumeration's own results.

Usage: python3 rules.py SYNTH.json OUT.json IDOL_LIB C_ROOT ...
"""

import hashlib
import json
import os
import sys
import time

import z3

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from bv import Sem, parse  # noqa: E402
from nf import zrange  # noqa: E402
from synth import COMM, concrete, cost, leaves, masked_inputs, OPS  # noqa: E402
from loops import exact, free, is_num  # noqa: E402
from units import collect_cached as collect_all, sexpr  # noqa: E402
from forcing import FORCED, REFUSED, Schema  # noqa: E402

M64 = (1 << 64) - 1


def i64(v):
    v &= M64
    return v - (1 << 64) if v >> 63 else v


def sealed(site):
    """The held-out half: by a hash of the file's path, never by content."""
    f = site.split(" ", 1)[1].split(":")[0]
    return hashlib.sha256(f.encode()).digest()[0] & 1 == 1


# ---------------------------------------------------------------- shapes


def subs(t, acc):
    acc.add(t)
    if not isinstance(t, str):
        for x in (t[2:] if t[0] in ("idx", "call") else t[1:]):
            subs(x, acc)
    return acc


def generalize(a, b):
    """lhs and rhs with shared pieces as holes and constants as params;
    the params' values; the holes' pieces."""
    shared = {x for x in subs(a, set()) & subs(b, set()) if not (isinstance(x, str) and is_num(x))}
    holes, params = {}, {}

    def go(t, side):
        if t in shared and (t in holes or side == "l"):
            if t not in holes:
                holes[t] = f"?{len(holes)}"
            return holes[t]
        if isinstance(t, str):
            if is_num(t):
                if side == "l":
                    k = f"${len(params)}"
                    params[k] = i64(int(t))
                    return k
                return ("#lit", i64(int(t)))
            if t not in holes:
                holes[t] = f"?{len(holes)}"
            return holes[t]
        if t[0] in ("idx", "call"):
            if t not in holes:
                holes[t] = f"?{len(holes)}"
            return holes[t]
        return (t[0], *[go(x, side) for x in t[1:]])

    lhs = go(a, "l")
    rhs = go(b, "r")
    return lhs, rhs, params, {v: k for k, v in holes.items()}


def shape(t):
    if isinstance(t, str):
        return "$" if t.startswith("$") else t
    if t[0] == "#lit":
        return "#"
    return (t[0], *[shape(x) for x in t[1:]])


def lits(t, acc):
    if not isinstance(t, str):
        if t[0] == "#lit":
            acc.append(t[1])
        else:
            for x in t[1:]:
                lits(x, acc)
    return acc


# ---------------------------------------------------------------- fitting


def log2(c):
    return c.bit_length() - 1 if c > 0 and c & (c - 1) == 0 else None


TEMPLATES = [  # name, value from a param, needs
    ("id", lambda c: c, ()),
    ("dec", lambda c: c - 1, ()),
    ("log2", log2, ("pow2",)),
    ("pow2of", lambda c: (1 << c) if 0 <= c < 63 else None, ("shift",)),
    ("inc", lambda c: c + 1, ()),
    ("neg", lambda c: -c, ()),
    ("not", lambda c: ~c, ()),
    ("w64", lambda c: 64 - c, ()),
    ("w32", lambda c: 32 - c, ()),
    ("lowmask", lambda c: (1 << c) - 1 if 0 <= c < 63 else None, ("shift",)),
]


def fit(groups):
    """For each right-hand constant, the template over one left param that
    reproduces it in every instance, or the literal when it never varies."""
    first = groups[0]
    nl = len(lits(first[1], []))
    choice = []
    for j in range(nl):
        vals = [lits(g[1], [])[j] for g in groups]
        found = None
        for name, f, _ in TEMPLATES:
            for p in first[2]:
                if all(f(g[2][p]) is not None and i64(f(g[2][p])) == vals[n] for n, g in enumerate(groups)):
                    found = (name, p)
                    break
            if found:
                break
        if found is None:
            if len(set(vals)) != 1:
                return None
            found = ("lit", vals[0])
        choice.append(found)
    return choice


def instantiate(rhs, choice, params):
    """rhs with each literal replaced by its fitted value (None if a
    template does not apply to these params)."""
    it = iter(choice)

    def go(t):
        if isinstance(t, str):
            return t
        if t[0] == "#lit":
            name, p = next(it)
            if name == "lit":
                return str(p)
            v = dict((n, f) for n, f, _ in TEMPLATES)[name](params[p])
            if v is None:
                raise ValueError
            return str(i64(v))
        return (t[0], *[go(x) for x in t[1:]])

    return go(rhs)


# ---------------------------------------------------------------- premises


WIDTHS = [(0, 255), (0, 65535), (0, 2**32 - 1), (0, 2**63 - 1)]


def hole_range(piece, doms):
    r = zrange(masked_inputs(piece, {x: doms.get(x, "i64") for x in free(piece)}) if not isinstance(piece, str)
               else (masked_inputs(piece, {piece: doms.get(piece, "i64")})))
    if r is None or r[0] < -(1 << 63) or r[1] > (1 << 63) - 1:
        return None
    return r


def premise_pool(insts):
    """Facts every instance satisfies, weakest first within each kind."""
    pool = []
    p0 = insts[0]["params"]
    for p in p0:
        vs = [g["params"][p] for g in insts]
        if all(v > 0 and v & (v - 1) == 0 for v in vs):
            pool.append(("pow2", p))
        if all(v > 0 for v in vs):
            pool.append(("pos", p))
        if all(0 <= v < 63 for v in vs):
            pool.append(("shift", p))
    ks = sorted(p0)
    for p in ks:
        vs = [g["params"][p] for g in insts]
        if all(v >= 0 and v & (v + 1) == 0 for v in vs):
            pool.append(("lowmask", p))
    for i, p in enumerate(ks):
        for q in ks[i + 1:]:
            if all(g["params"][p] == g["params"][q] for g in insts):
                pool.append(("eqp", p, q))
            elif all(g["params"][p] & g["params"][q] == 0 for g in insts):
                pool.append(("andzero", p, q))
    for h in insts[0]["holes"]:
        rs = [g["ranges"].get(h) for g in insts]
        if all(r is not None and r[0] >= 0 for r in rs):
            hi = max(r[1] for r in rs)
            for lo_, top in WIDTHS:
                if hi <= top:
                    pool.append(("range", h, 0, top))
                    break
    return pool


def holds(prem, params, ranges):
    k = prem[0]
    if k == "pow2":
        v = params[prem[1]]
        return v > 0 and v & (v - 1) == 0
    if k == "pos":
        return params[prem[1]] > 0
    if k == "shift":
        return 0 <= params[prem[1]] < 63
    if k == "eqp":
        return params[prem[1]] == params[prem[2]]
    if k == "andzero":
        return params[prem[1]] & params[prem[2]] == 0
    if k == "lowmask":
        v = params[prem[1]]
        return v >= 0 and v & (v + 1) == 0
    if k == "range":
        r = ranges.get(prem[1])
        return r is not None and prem[2] <= r[0] and r[1] <= prem[3]
    return False


# ---------------------------------------------------------------- proof


def zof(t):
    """An Idol term with template leaves as Idol terms over param names."""
    if isinstance(t, str):
        return t.replace("?", "h_").replace("$", "p_") if not is_num(t) else t
    if t[0] == "#t":
        name, p = t[1], t[2].replace("$", "p_")
        return {"id": p, "dec": ("-", p, "1"), "inc": ("+", p, "1"), "neg": ("neg", p), "not": ("~", p),
                "w64": ("-", "64", p), "w32": ("-", "32", p), "pow2of": ("<<", "1", p),
                "lowmask": ("-", ("<<", "1", p), "1"), "log2": "k_" + p}[name]
    return (t[0], *[zof(x) for x in t[1:]])


def symbolic_rhs(rhs, choice):
    it = iter(choice)

    def go(t):
        if isinstance(t, str):
            return t
        if t[0] == "#lit":
            name, p = next(it)
            return str(p) if name == "lit" else ("#t", name, p)
        return (t[0], *[go(x) for x in t[1:]])

    return go(rhs)


def prove_one(lhs, rhs_sym, choice, prems, fixed, timeout):
    """One solver call: holes symbolic; params symbolic unless fixed."""
    sem = Sem()

    def sub(t):
        if isinstance(t, str):
            return str(fixed[t]) if t in fixed else t
        if t[0] == "#t" and t[2] in fixed:
            v = dict((n, f) for n, f, _ in TEMPLATES)[t[1]](fixed[t[2]])
            return str(i64(v))
        return (t[0], *[sub(x) for x in t[1:]])

    a, b = sem.term(zof(sub(lhs))), sem.term(zof(sub(rhs_sym)))
    s = z3.Solver()
    s.set("timeout", timeout)
    W = 64
    for name, p in choice:
        if p in fixed or name == "lit":
            continue
        if name == "log2":
            k, v = sem.var("k_" + p.replace("$", "p_")), sem.var(p.replace("$", "p_"))
            s.add(k >= 0, k <= 62, v == z3.BitVecVal(1, W) << k)
        if name in ("pow2of", "lowmask"):
            v = sem.var(p.replace("$", "p_"))
            s.add(v >= 0, v <= 62)
    for pr in prems:
        if pr[0] in ("pow2", "pos", "shift", "lowmask") and pr[1] in fixed:
            continue
        if pr[0] == "pow2":
            v = sem.var(pr[1].replace("$", "p_"))
            s.add(v > 0, v & (v - 1) == 0)
        elif pr[0] == "pos":
            s.add(sem.var(pr[1].replace("$", "p_")) > 0)
        elif pr[0] == "shift":
            v = sem.var(pr[1].replace("$", "p_"))
            s.add(v >= 0, v < 63)
        elif pr[0] == "range":
            v = sem.var(pr[1].replace("?", "h_"))
            s.add(v >= pr[2], v <= pr[3])
        elif pr[0] in ("andzero", "lowmask"):
            zs = []
            for x in pr[1:]:
                zs.append(z3.BitVecVal(fixed[x] & M64, W) if x in fixed else sem.var(x.replace("$", "p_")))
            if pr[0] == "andzero":
                s.add(zs[0] & zs[1] == 0)
            else:
                s.add(zs[0] >= 0, zs[0] & (zs[0] + 1) == 0)
        elif pr[0] == "eqp":
            x, y = pr[1], pr[2]
            zx = z3.BitVecVal(fixed[x] & M64, W) if x in fixed else sem.var(x.replace("$", "p_"))
            zy = z3.BitVecVal(fixed[y] & M64, W) if y in fixed else sem.var(y.replace("$", "p_"))
            s.add(zx == zy)
    s.add(a != b)
    r = s.check()
    return "proved" if r == z3.unsat else ("refuted" if r == z3.sat else "unknown")


def params_of(t, acc):
    if isinstance(t, str):
        if t.startswith("$"):
            acc.add(t)
    else:
        for x in t[1:]:
            params_of(x, acc)
    return acc


def prove(lhs, rhs_sym, choice, prems, timeout=8000):
    """The rule for every value of every hole and parameter that meets the
    premises. A parameter the premises confine to a finite set (a power of
    two, a shift amount: 63 values each) is split into its cases, each one
    a solver call with that constant, when the cases number at most 4096;
    the split covers the whole set, so it is a proof, not a sample. Other
    parameters stay symbolic."""
    import itertools
    ps = sorted(params_of(lhs, set()))
    dom = {}
    for pr in prems:
        if pr[0] == "pow2":
            dom[pr[1]] = [1 << k for k in range(63)]
        elif pr[0] == "lowmask" and pr[1] not in dom:
            dom[pr[1]] = [(1 << k) - 1 for k in range(64)]
        elif pr[0] == "shift" and pr[1] not in dom:
            dom[pr[1]] = list(range(63))
    fin = [p for p in ps if p in dom]
    n = 1
    for p in fin:
        n *= len(dom[p])
    if fin and n <= 4096:
        v = prove_one(lhs, rhs_sym, choice, prems, {}, 3000)   # symbolic first: one call when it closes
        if v != "unknown":
            return v
        covered = 0
        for vals in itertools.product(*[dom[p] for p in fin]):
            fixed = dict(zip(fin, vals))
            # a case outside a premise on its fixed parameters is no case:
            # prove_one drops such premises, so checking it there refuted
            # true rules (found by Idol's learner, clear/learn_check.py:
            # a pow2 parameter that lowmask also confines to 1)
            if not all(holds(pr, fixed, {}) for pr in prems
                       if pr[0] != "range" and all(x in fixed for x in pr[1:])):
                continue
            covered += 1
            v = prove_one(lhs, rhs_sym, choice, prems, fixed, timeout)
            if v != "proved":
                return v
        return "proved" if covered else "unknown"
    return prove_one(lhs, rhs_sym, choice, prems, {}, timeout)


def needs(choice):
    out = set()
    for name, p in choice:
        for n, _, req in TEMPLATES:
            if n == name:
                out |= {(r, p) for r in req}
    return out


def learn(steps):
    groups = {}
    for st in steps:
        lhs, rhs, params, holes = generalize(st["a"], st["b"])
        key = (shape(lhs), shape(rhs))
        groups.setdefault(key, []).append({"lhs": lhs, "rhs": rhs, "params": params, "holes": holes,
                                           "ranges": {h: hole_range(p, st["doms"]) for h, p in holes.items()},
                                           "site": st["site"]})
    rules, failed = [], 0
    for key, insts in groups.items():
        choice = fit([(g["lhs"], g["rhs"], g["params"]) for g in insts])
        if choice is None:  # an empty choice (no constant on the right) is a fit
            failed += 1
            continue
        lhs, rhs_sym = insts[0]["lhs"], symbolic_rhs(insts[0]["rhs"], choice)
        req = needs(choice)
        if not all(holds((r, p), g["params"], g["ranges"]) for g in insts for r, p in req):
            failed += 1
            continue
        pool = [p for p in premise_pool(insts) if (p[0], p[1]) not in req]
        eqs = [p for p in pool if p[0] == "eqp"]
        rest = [p for p in pool if p[0] != "eqp"]
        pairs = [[p, q] for i, p in enumerate(rest) for q in rest[i + 1:]][:40]
        tries = [[]] + [[p] for p in pool] + ([eqs] if len(eqs) > 1 else []) + \
            [eqs + [p] for p in rest if eqs] + pairs + ([pool] if len(pool) > 1 else [])
        got = None
        for extra in tries:
            prems = sorted(req) + extra
            v = prove(lhs, rhs_sym, choice, prems)
            if v == "proved":
                got = prems
                break
        if got is None:
            failed += 1
            continue
        rules.append({"lhs": lhs, "rhs": insts[0]["rhs"], "choice": choice, "premises": got,
                      "instances": len(insts), "sites": sorted({g["site"] for g in insts}),
                      "text": f"{sexpr(lhs)} -> {sexpr(rhs_sym)}" + (f" if {got}" if got else "")})
    return rules, len(groups), failed


# ---------------------------------------------------------------- applying


def match(p, t, b):
    if isinstance(p, str):
        if p.startswith("?"):
            if p in b:
                return b[p] == t
            b[p] = t
            return True
        if p.startswith("$"):
            if not (isinstance(t, str) and is_num(t)):
                return False
            v = i64(int(t))
            if p in b:
                return b[p] == v
            b[p] = v
            return True
        return p == t
    if isinstance(t, str) or t[0] != p[0] or len(t) != len(p):
        return False
    if p[0] in COMM and len(p) == 3:
        for order in ((1, 2), (2, 1)):
            bb = dict(b)
            if match(p[1], t[order[0]], bb) and match(p[2], t[order[1]], bb):
                b.clear()
                b.update(bb)
                return True
        return False
    return all(match(x, y, b) for x, y in zip(p[1:], t[1:]))


def build(rhs, choice, b):
    params = {k: v for k, v in b.items() if k.startswith("$")}
    t = instantiate(rhs, choice, params)

    def go(u):
        if isinstance(u, str):
            return b[u] if u.startswith("?") else u
        return (u[0], *[go(x) for x in u[1:]])

    return go(t)


def outside_grammar(s):
    """synth.py does not search this subterm (too many inputs, constants
    or operators)."""
    ins, cs = leaves(s, (set(), set()))
    return not (1 <= len(ins) <= 3 and len(cs) <= 6 and cost(s, False) <= 40)


def to_pattern(t):
    """A rule's left side as a forcing-rule pattern: a parameter is a hole
    whose value must be a constant (checked as a side condition)."""
    if isinstance(t, str):
        return "?" + t[1:] + "#" if t.startswith("$") else t
    return (t[0], *[to_pattern(x) for x in t[1:]])


def schema(r):
    """The forcing-rule schema for one learned rule (idol-lib
    metamath/contract.md): the certificate is the scan of the left side for
    every hole the right side and the premises read."""
    holes_rhs = set()

    def hs(t):
        if isinstance(t, str):
            if t.startswith("?"):
                holes_rhs.add(t)
        elif t[0] != "#lit":
            for x in t[1:]:
                hs(x)
    hs(r["rhs"])
    used = holes_rhs | {p for name, p in r["choice"] if name != "lit"} | \
        {x for pr in r["premises"] for x in pr[1:] if isinstance(x, str)}
    need = {("?" + x[1:] + "#") if x.startswith("$") else x for x in used}

    def unpat(b):
        out = {}
        for k, v in b.items():
            if k.endswith("#"):
                out["$" + k[1:-1]] = i64(int(v))
            else:
                out[k] = v
        return out

    def side(b, doms):
        for k, v in b.items():
            if k.endswith("#") and not (isinstance(v, str) and is_num(v)):
                return "parameter is not a constant"
        bb = unpat(b)
        params = {k: v for k, v in bb.items() if k.startswith("$")}
        ranges = {pr[1]: hole_range(bb[pr[1]], doms) for pr in r["premises"] if pr[0] == "range"}
        for pr in r["premises"]:
            if not holds(pr, params, ranges):
                return f"premise {pr[0]} not shown for this instance"
        return True

    def build_(b):
        return build(r["rhs"], r["choice"], unpat(b))

    pat = to_pattern(r["lhs"])
    consts = {h: (lambda v: isinstance(v, str) and is_num(v)) for h in need | set(_holes(pat)) if h.endswith("#")}
    return Schema(r["text"], pat, needs=sorted(need), comm=COMM, build=build_, side=side, kinds=consts)


def _holes(t, acc=None):
    acc = [] if acc is None else acc
    if isinstance(t, str):
        if t.startswith("?"):
            acc.append(t)
    else:
        for x in t[1:]:
            _holes(x, acc)
    return acc


def rewrite(t, rules, doms, log, verdicts=None):
    """Bottom up, each subterm meets every rule's schema: a forced value
    that costs less replaces it; a refusal or UNKNOWN leaves it to general
    search. Nothing is cached between subterms or components."""
    if isinstance(t, str):
        return t
    if t[0] in ("idx", "call"):
        t = (t[0], t[1], *[rewrite(x, rules, doms, log, verdicts) for x in t[2:]])
    else:
        t = (t[0], *[rewrite(x, rules, doms, log, verdicts) for x in t[1:]])
    if t[0] not in OPS:
        return t
    best, which = t, None
    for n, r in enumerate(rules):
        sc = r.get("_schema")
        if sc is None:
            sc = r["_schema"] = schema(r)
        if sc.pattern[0] != t[0]:
            continue
        verdict, val = sc.use(t, doms)
        if verdicts is not None:
            # a pattern that does not fit is no refusal: count it apart
            k = "no match" if verdict == REFUSED and val == "no match" else verdict
            verdicts[k] = verdicts.get(k, 0) + 1
        if verdict != FORCED:
            continue
        if cost(val) < cost(best):
            best, which = val, n
    if which is not None:
        log.append({"rule": which, "from": sexpr(t)[:300], "to": sexpr(best)[:300],
                    "outside_grammar": outside_grammar(t)})
        return rewrite(best, rules, doms, log, verdicts) if best != t else best
    return best


def main():
    synth_p, out_p, idol = sys.argv[1:4]
    croots = sys.argv[4:]
    S = json.load(open(synth_p))
    t0 = time.time()
    units, _ = collect_all(idol, croots, [])
    collect_s = time.time() - t0
    comp = {}
    for u in units:
        if u.lang == "py":
            continue
        doms = dict(u.types) if u.lang == "c" else {}
        for name, t in u.comps.items():
            if not isinstance(t, str):
                comp[f"{u.lang} {u.site}:{name}"] = (t, doms)
    steps = []
    for r in S["rewrites"]:
        if sealed(r["site"]):
            continue
        doms = comp.get(r["site"], (None, {}))[1]
        for st in r["steps"]:
            if st.get("proof") in ("nf", "solver"):
                steps.append({"a": parse(st["from"]), "b": parse(st["to"]), "doms": doms, "site": r["site"]})
    t1 = time.time()
    rules, ngroups, failed = learn(steps)
    learn_s = time.time() - t1
    enum = {r["site"]: r for r in S["rewrites"]}
    t2 = time.time()
    rewrite_s = [0.0]
    verdicts = {}
    rows, stats = [], {"sealed": {"components": 0, "rewritten": 0, "cycles_before": 0, "cycles_after": 0,
                                  "applications": 0, "outside_grammar": 0, "whole_proofs": {}, "disagree": 0,
                                  "enum_rewritten": 0, "enum_cycles_after": 0, "both": 0, "rules_only": 0,
                                  "enum_only": 0, "rules_cheaper": 0, "enum_cheaper": 0, "same_cost": 0},
                       "learning": {"components": 0, "rewritten": 0}}
    for site, (t, doms) in sorted(comp.items()):
        half = "sealed" if sealed(site) else "learning"
        st = stats[half]
        st["components"] += 1
        log = []
        tr = time.time()
        t2_ = rewrite(t, rules, doms, log, verdicts if half == "sealed" else None)
        if half == "sealed":
            rewrite_s[0] += time.time() - tr
        c1, c2 = cost(t), cost(t2_)
        if half == "learning":
            st["rewritten"] += c2 < c1
            continue
        e = enum.get(site)
        ce = e["cycles"][1] if e else c1
        st["cycles_before"] += c1
        st["enum_cycles_after"] += ce
        st["enum_rewritten"] += e is not None
        ok = True
        how = None
        if c2 < c1:
            d = {x: doms.get(x, "i64") for x in free(t)}
            how = exact(masked_inputs(t, d), masked_inputs(t2_, d), 20000)
            ok = concrete(masked_inputs(t, d), masked_inputs(t2_, d), d)
            st["whole_proofs"][how] = st["whole_proofs"].get(how, 0) + 1
            st["disagree"] += not ok
        if c2 < c1 and ok and how in ("nf", "solver"):
            st["rewritten"] += 1
            st["cycles_after"] += c2
            st["applications"] += len(log)
            st["outside_grammar"] += sum(x["outside_grammar"] for x in log)
            rows.append({"site": site, "cycles": [c1, c2], "enum_cycles": ce, "proof": how, "steps": log,
                         "before": sexpr(t), "after": sexpr(t2_)})
        else:
            c2 = c1
            st["cycles_after"] += c1
        if e and c2 < c1:
            st["both"] += 1
        elif c2 < c1:
            st["rules_only"] += 1
        elif e:
            st["enum_only"] += 1
        if e or c2 < c1:
            st["rules_cheaper"] += c2 < ce
            st["enum_cheaper"] += ce < c2
            st["same_cost"] += ce == c2
    apply_s = time.time() - t2
    # enumeration on the same sealed components, timed the same way, so
    # the two costs compare like for like: enumeration alone, and the
    # rules first with enumeration only on what they leave
    enum = None
    if os.environ.get("RULES_ENUM"):
        from synth import Synth, subterms
        sealed_comps = [(t, d) for site, (t, d) in sorted(comp.items()) if sealed(site)]

        def accept(items, outs, st):
            # the same acceptance as every other rewrite here: the whole
            # output proved equal to its original and agreeing on random
            # inputs, else the original is kept
            res = []
            for (t, d), x in zip(items, outs):
                if cost(x) < cost(t):
                    dd = {v: d.get(v, "i64") for v in free(t)}
                    how = exact(masked_inputs(t, dd), masked_inputs(x, dd), 20000)
                    ok = how in ("nf", "solver") and concrete(masked_inputs(t, dd), masked_inputs(x, dd), dd)
                    st["checked"] = st.get("checked", 0) + 1
                    st["rejected"] = st.get("rejected", 0) + (not ok)
                    x = x if ok else t
                res.append(x)
            return res

        def run_enum(items):
            t3 = time.time()
            sy = Synth()
            jobs = []
            for t, d in items:
                jobs += [(x, d) for x in subterms(t, set())]
            sy.prepare(jobs)
            outs = []
            for t, d in items:
                lg = []
                t_ = sy.rewrite(t, d, lg)
                for _ in range(3):
                    t3_ = sy.rewrite(t_, d, lg)
                    if t3_ == t_:
                        break
                    t_ = t3_
                outs.append(t_)
            return outs, time.time() - t3, dict(sy.stats)

        alone, e1_s, e1_st = run_enum(sealed_comps)
        t5 = time.time()
        v1 = {}
        alone = accept(sealed_comps, alone, v1)
        e1_s += time.time() - t5
        t4 = time.time()
        pre = [(rewrite(t, rules, d, []), d) for t, d in sealed_comps]
        r_s = time.time() - t4
        after, e2_s, e2_st = run_enum(pre)
        t5 = time.time()
        v2 = {}
        after = accept(sealed_comps, after, v2)   # checked against the originals, not the rule outputs
        e2_s += time.time() - t5
        c0 = sum(cost(t) for t, _ in sealed_comps)
        c1 = sum(min(cost(t), cost(x)) for (t, _), x in zip(sealed_comps, alone))
        c2 = sum(min(cost(t), cost(x)) for (t, _), x in zip(sealed_comps, after))
        enum = {"components": len(sealed_comps), "cycles_before": c0,
                "enumeration_alone": {"seconds": round(e1_s, 1), "cycles_after": c1, "whole_checks": v1,
                                      "subterms_searched": e1_st["subterms"], "libraries": e1_st["libraries"],
                                      "library_terms": e1_st["library_terms"]},
                "rules_then_enumeration": {"seconds": round(r_s + e2_s, 1), "rules_seconds": round(r_s, 2), "whole_checks": v2,
                                           "cycles_after": c2, "subterms_searched": e2_st["subterms"],
                                           "libraries": e2_st["libraries"], "library_terms": e2_st["library_terms"]}}
    def txt(t):
        # schema builds may leave a constant as an int
        if isinstance(t, (int, str)):
            return str(t)
        return "(" + str(t[0]) + "".join(" " + txt(x) for x in t[1:]) + ")"

    fam = {}
    for r in rules:
        ops = {x for x in txt(r["lhs"]).replace("(", " ").split() if x in OPS}
        rops = {x for x in txt(r["rhs"]).replace("(", " ").split() if x in OPS}
        if ops & {"%", "//", "*"} and rops & {"&", ">>", "<<"}:
            f = "strength reduction"
        elif any(p[0] == "range" for p in r["premises"]):
            f = "range / mask elimination"
        elif "ite" in ops or "eq" in ops or "ne" in ops or "neg" in ops:
            f = "select and compare"
        elif ops & {"&", "|", "^"}:
            f = "bitwise algebra"
        else:
            f = "arithmetic algebra"
        r["family"] = f
        fam[f] = fam.get(f, 0) + 1
    res = {"stats": {"learning_steps": len(steps), "groups": ngroups, "rules": len(rules), "not_rules": failed,
                     "families": fam, **stats, "collect_s": round(collect_s, 1), "learn_s": round(learn_s, 1),
                     "apply_s": round(apply_s, 1),
                     "rules_sealed_s": round(rewrite_s[0], 2),
                     "forcing_verdicts_sealed": verdicts, "search_vs_rules": enum,
                     "enum_wall_s_all": S["stats"].get("wall_s")},
           "rules": [{k: v for k, v in r.items() if k not in ("lhs", "rhs", "_schema")} | {"lhs": txt(r["lhs"]), "rhs": txt(r["rhs"]),
                     "certified": schema(r).certified}
                     for r in rules],
           "sealed_rewrites": rows}
    json.dump(res, open(out_p, "w"), indent=1, default=str)
    print(json.dumps(res["stats"], indent=1, default=str))


if __name__ == "__main__":
    main()
