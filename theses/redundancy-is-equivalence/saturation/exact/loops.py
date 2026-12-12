"""Whole loops and whole functions on the one graph, across Idol, C and
Python, matched by behaviour instead of by names.

A match between two units A and B is a renaming s of A's inputs onto B's
inputs, and a domain for each input (the C type B gives it, or one
uniform domain when neither side is typed), such that the matched
components are equal as functions:

    A.comp[v] with every input x read as mask(s(x))  ==  B.comp[s(v)]

decided exactly by the normal form (nf.py) or the solver (bv.py). For a
loop the components are next-state terms; a match is

  - step: a set of state variables closed on both sides (their next
    values read no unmatched state) whose next values agree; then any
    common number of iterations agrees on them (Lean Loops.stepcongr);
  - run: a step match whose guards also agree and read only matched
    state; then the whole loop agrees on them, whatever the trip count
    (Lean Loops.runcongr).

The renaming is part of the claim: it says which input of B plays the
part of which input of A, including which array read corresponds to
which (an Idol read w[j + 1] against a C read w[i] says the arrays line
up one place apart). Both are reported with every match.

After loops are matched, every loop result atom of a run class is
renamed to the class's own atom, so functions that contain matched
loops become comparable as wholes, and nested loops match bottom up.

Usage: python3 loops.py OUT.json IDOL_LIB C_ROOTS... -- PY_ROOTS...
"""

import itertools
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from units import collect_all, mask, names, sexpr, is_num  # noqa: E402
from sem import M64, mix, ev  # noqa: E402
from nf import nfkey  # noqa: E402

M32 = (1 << 32) - 1


def wrapv(v):
    v &= M64
    return v - (1 << 64) if v >> 63 else v


def maskval(x, dom):
    if dom in ("u8", "u16", "u32"):
        return x & ((1 << int(dom[1:])) - 1)
    if dom in ("i8", "i16", "i32"):
        w = int(dom[1:])
        x &= (1 << w) - 1
        return x - (1 << w) if x >> (w - 1) else x
    return wrapv(x)


# -------------------------------------------------------------- evaluation


def compile_term(t):
    fns = []

    def go(t):
        if isinstance(t, str):
            if is_num(t):
                return str(wrapv(int(t)))
            return f"E[{t!r}]"
        h, *k = t
        if h == "py":
            fns.append(lambda E, t=t: ev(t, E, [0]))
            return f"F[{len(fns) - 1}](E)"
        if h in ("idx", "call", "pycall", "pyidx"):
            fns.append(lambda E, t=t: ev(t, E, [0]))
            return f"F[{len(fns) - 1}](E)"
        a = [go(x) for x in k]
        if h == "+":
            return f"W({a[0]}+{a[1]})"
        if h == "-":
            return f"W({a[0]}-{a[1]})"
        if h == "*":
            return f"W({a[0]}*{a[1]})"
        if h == "neg":
            return f"W(-{a[0]})"
        if h == "~":
            return f"W(~{a[0]})"
        if h == "<<":
            return f"W({a[0]}<<({a[1]}&63))"
        if h == ">>":
            return f"({a[0]}>>({a[1]}&63))"
        if h == "&":
            return f"({a[0]}&{a[1]})"
        if h == "|":
            return f"({a[0]}|{a[1]})"
        if h == "^":
            return f"({a[0]}^{a[1]})"
        if h in ("//", "%"):
            return f"D{'Q' if h == '//' else 'R'}({a[0]},{a[1]})"
        if h == "lt":
            return f"int({a[0]}<{a[1]})"
        if h == "le":
            return f"int({a[0]}<={a[1]})"
        if h == "eq":
            return f"int({a[0]}=={a[1]})"
        if h == "ne":
            return f"int({a[0]}!={a[1]})"
        if h == "ult":
            return f"int(({a[0]}&{M64})<({a[1]}&{M64}))"
        if h == "ite":
            return f"({a[1]} if {a[0]}!=0 else {a[2]})"
        raise ValueError(h)

    code = go(t)
    # the code is built here from a parsed term: integer literals pass
    # through int() and names through repr(), so nothing from the source
    # text is executed
    f = eval(f"lambda E: {code}", {"W": wrapv, "F": fns, "DQ": dq, "DR": dr})
    return f


def dr(x, y):
    if y == 0:
        return 0
    return x % y   # floored, as Idol


def dq(x, y):
    if y == 0:
        return 0
    return wrapv(x // y)


# Fingerprints use only values every domain reads the same way: below
# 2^8 ("small": also bytes) or below 2^31 ("mid"). Two units equal on
# any domain agree there, so a fingerprint never keeps a true match from
# being tried; the exact check decides it under the right domains.
LIMIT = {"small": 1 << 8, "mid": 1 << 31}
STREAMS = {m: [[mix(0x51ED ^ (k << 20) ^ (i << 4) ^ len(m)) % L for i in range(16)] for k in range(32)]
           for m, L in LIMIT.items()}
PROBES = {m: [mix(0xA11CE ^ i ^ len(m)) % L for i in range(4)] for m, L in LIMIT.items()}
BASE = {m: mix(0xBA5E ^ len(m)) % L for m, L in LIMIT.items()}


def canon(f, vs, mode):
    """Fingerprint of f as a function of vs up to renaming: inputs are
    ordered by how the output reacts to each alone; ties are tried in
    every order (at most 120) and the least fingerprint kept, with every
    order that reaches it."""
    if len(vs) > 14:
        return None
    try:
        sig = {}
        for v in vs:
            row = []
            for p in PROBES[mode]:
                E = {u: BASE[mode] for u in vs}
                E[v] = p
                row.append(f(E))
            sig[v] = tuple(row)
        groups = {}
        for v in vs:
            groups.setdefault(sig[v], []).append(v)
        keys = sorted(groups)
        n = 1
        for k in keys:
            for i in range(2, len(groups[k]) + 1):
                n *= i
        if n > 120:
            return None
        best, orders = None, []
        for combo in itertools.product(*[itertools.permutations(groups[k]) for k in keys]):
            order = [v for g in combo for v in g]
            outs = []
            for i in range(16):
                E = {v: STREAMS[mode][pos][i] for pos, v in enumerate(order)}
                outs.append(f(E))
            fp = tuple(outs)  # the outputs themselves: no hash, no collisions
            if best is None or fp < best:
                best, orders = fp, [order]
            elif fp == best:
                orders.append(order)
        return best, orders
    except (KeyError, ValueError, ZeroDivisionError, OverflowError, RecursionError):
        return None


# ---------------------------------------------------------------- matching


def free(t):
    return sorted(names(t, set()))


def trivial(t):
    """A copy, a constant or a counter step reads at most one input and
    says nothing alone: a match needs a component that reads two."""
    return isinstance(t, str) or len(free(t)) < 2


class Prep:
    """Per-unit fingerprints of its components, in each domain mode."""

    def __init__(self, u):
        self.u = u
        self.typed = u.lang == "c"
        self.comps = {}
        keys = list(u.comps)
        if u.kind == "loop":
            keys = [v for v in u.state if v in u.comps]
        self.keys = keys
        self.fps = {}  # (var, mode) -> (fp, orders)
        self.fns = {}
        for v in keys + (["@guard"] if u.guard is not None else []):
            t = u.guard if v == "@guard" else u.comps[v]
            if isinstance(t, str):
                vs = [] if is_num(t) else [t]
                f = (lambda E, t=t: wrapv(int(t))) if is_num(t) else (lambda E, t=t: E[t])
            else:
                try:
                    f = compile_term(t)
                except (ValueError, RecursionError, SyntaxError, MemoryError):
                    continue
                vs = free(t)
            self.fns[v] = (f, vs)
            for m in LIMIT:
                c = canon(f, vs, m)
                if c is not None:
                    self.fps[(v, m)] = c


NARROW = ("u8", "u16", "i8", "i16")


def narrow(p, v):
    """A C component reading a byte or half-word: only small values read
    the same in both languages there."""
    return p.typed and v in p.u.comps and any(
        p.u.types.get(x) in NARROW for x in free(p.u.comps[v]))


def keymode(p, v):
    return "small" if narrow(p, v) else "mid"


def modes_pair(a, b):
    return [(m, m) for m in LIMIT]


def fpmatch(a, v, b, w):
    """Mid values when neither side reads a byte, else small values. When
    neither side is typed, small values are tried too: two untyped units
    can agree only where bytes stay bytes, which the byte precondition in
    verify then states and proves."""
    m = "small" if (narrow(a, v) or narrow(b, w)) else "mid"
    fa, fb = a.fps.get((v, m)), b.fps.get((w, m))
    if fa and fb and fa[0] == fb[0]:
        return fa, fb, m
    if m == "mid" and not a.typed and not b.typed:
        fa, fb = a.fps.get((v, "small")), b.fps.get((w, "small"))
        if fa and fb and fa[0] == fb[0]:
            return fa, fb, "small"
    return None


def search(a, b, budget=4000):
    """Largest consistent renaming of a's matched components onto b's."""
    cands = {}
    for v in a.keys:
        lst = []
        for w in b.keys:
            r = fpmatch(a, v, b, w)
            if r:
                fa, fb, m = r
                lst.append((w, fa[1][:4], fb[1][:4], m, m))
        if lst:
            cands[v] = lst
    order = sorted(cands, key=lambda v: len(cands[v]))
    best = {"n": 0, "sig": {}, "pairs": {}}
    steps = [0]

    def extend(sig, inv, v, w, oa, ob):
        s, i = dict(sig), dict(inv)
        for x, y in [(v, w)] + list(zip(oa, ob)):
            if s.get(x, y) != y or i.get(y, x) != x:
                return None
            s[x], i[y] = y, x
        return s, i

    def rec(k, sig, inv, pairs):
        steps[0] += 1
        if steps[0] > budget:
            return
        if len(pairs) > best["n"]:
            best.update(n=len(pairs), sig=sig, pairs=dict(pairs))
        if k == len(order) or len(pairs) + (len(order) - k) <= best["n"]:
            return
        v = order[k]
        for (w, oas, obs, ma, mb) in cands[v]:
            if w in inv and inv[w] != v:
                continue
            for oa in oas:
                for ob in obs:
                    r = extend(sig, inv, v, w, oa, ob)
                    if r:
                        pairs[v] = (w, ma, mb)
                        rec(k + 1, r[0], r[1], pairs)
                        del pairs[v]
                        break
        rec(k + 1, sig, inv, pairs)

    rec(0, {}, {}, {})
    return best


def closed(u, comps, matched):
    st = set(u.state)
    return all(not (set(free(comps[v])) & st - matched) for v in matched)


def doms_for(a, b, sig, pairs, uniform):
    """Domain of each of b's inputs: its C type, else one uniform domain."""
    d = {}
    for v, (w, ma, mb) in pairs.items():
        for x in free(a.u.comps[v]):
            y = sig.get(x)
            if y is None:
                continue
            if b.typed:
                d[y] = b.u.types.get(y, "i64")
            elif a.typed:
                d[y] = a.u.types.get(x, "i64")
            else:
                d[y] = uniform
    return d


def rename(t, sig, dom):
    if isinstance(t, str):
        if is_num(t):
            return t
        y = sig.get(t)
        if y is None:
            raise KeyError(t)
        return mask(y, dom.get(y, "i64"))
    h, *k = t
    if h in ("call", "pycall"):
        return (h, k[0], *[rename(x, sig, dom) for x in k[1:]])
    if h in ("idx", "pyidx"):
        return (h, sig.get(k[0], k[0]), rename(k[1], sig, dom))
    return (h, *[rename(x, sig, dom) for x in k])


def masked(t, dom, typed):
    """b's side under the same domains, unless C already typed it."""
    if typed:
        return t
    return rename(t, {x: x for x in free(t)}, dom)


UNDECIDED = []  # every pair exact() could not settle, for the rule store


RETRY_MS = 20000


def exact(ta, tb, timeout=3000):
    """Normal form, else the solver. A solver "unknown" that used up its
    whole budget is a wall-clock verdict: the same pair can land either
    side of 3 s with the machine's load (the SHA-1 round step takes 3 to
    5 s). Such a pair is retried once at RETRY_MS, the budget the guarded
    checks already use, so a match does not depend on the load."""
    ka, kb = nfkey(ta), nfkey(tb)
    if ka is not None and ka == kb:
        return "nf"
    try:
        from bv import decide
        t0 = time.perf_counter()
        v = decide(sexpr(ta), sexpr(tb), timeout)[0]
        if v == "unknown" and timeout < RETRY_MS and time.perf_counter() - t0 >= 0.9 * timeout / 1000:
            v = decide(sexpr(ta), sexpr(tb), RETRY_MS)[0]
    except Exception:
        v = "unknown"
    r = {"equal": "solver", "differ": "differ"}.get(v, "unknown")
    if r == "unknown":
        UNDECIDED.append((sexpr(ta), sexpr(tb)))
    return r


def verify(a, b, best):
    """Exact check; untyped pairs are tried as 64-bit, then 32-bit. Where
    a component still fails, the 64-bit inputs it reads are tried once
    more below 2^63 (top bit clear): a match found so is conditional,
    stated with that precondition, and kept only if every restricted
    state variable stays below 2^63 after a step (the set is closed)."""
    tries = ["i64"] if (a.typed or b.typed) else ["i64", "u32", "i32"]
    out = None
    for uniform in tries:
        r = verify_in(a, b, best, uniform)
        if r is not None and (out is None or len(r["pairs"]) > len(out["pairs"])):
            out = r
    got = set(out["pairs"]) if out else set()
    failed = [v for v in best["pairs"] if v not in got]
    if failed:
        wide = {}
        for v in failed:
            if trivial(a.u.comps[v]):
                continue  # a counter fails only with the rest; leave it whole
            for x in free(a.u.comps[v]):
                y = best["sig"].get(x)
                if y is None or (b.typed and b.u.types.get(y, "i64") not in ("i64", "u64")):
                    continue
                if a.typed and a.u.types.get(x, "i64") not in ("i64", "u64"):
                    continue
                wide[y] = True
        if wide:
            r = verify_in(a, b, best, "i64", frozenset(wide))
            if r is not None and (out is None or len(r["pairs"]) > len(out["pairs"])):
                out = r
            # neither side types its byte reads (Idol, Python): try once more
            # with each read input taken as a byte, a stated precondition on
            # the input data (it is not state, so there is nothing to close)
            reads = frozenset(y for y in wide if y.startswith("r:"))
            if reads and not (a.typed or b.typed) and (out is None or len(out["pairs"]) < len(best["pairs"])):
                r = verify_in(a, b, best, "i64", frozenset(wide) - reads, reads)
                if r is not None and (out is None or len(r["pairs"]) > len(out["pairs"])):
                    out = r
    got = set(out["pairs"]) if out else set()
    if any(v not in got for v in best["pairs"]) and (getattr(a.u, "inv", None) or getattr(b.u, "inv", None)):
        r = verify_guarded(a, b, best)
        if r is not None and (out is None or len(r["pairs"]) > len(out["pairs"])):
            out = r
    return out


def conj(*ts):
    out = None
    for t in ts:
        out = ("ne", t, "0") if out is None else ("ite", ("ne", out, "0"), ("ne", t, "0"), "0")
    return out or "1"


def within(x, lo, hi):
    return conj(("le", str(lo), x), ("le", x, str(hi)))


def subst_names(t, m):
    if isinstance(t, str):
        return m.get(t, t)
    h, *k = t
    if h in ("call", "pycall", "idx", "pyidx"):
        return (h, k[0], *[subst_names(x, m) for x in k[1:]])
    return (h, *[subst_names(x, m) for x in k])


def holds(cond, assume, timeout=20000):
    """cond is true (non-zero) on every input where assume holds."""
    return exact(("ite", ("ne", assume, "0"), ("ne", cond, "0"), "1"), "1", timeout) in ("nf", "solver")


def verify_guarded(a, b, best):
    """Match two loops on the iterations they actually make: assume each
    side's counter invariants (start <= i <= N for a counter stepping by
    one under i < N) and both guards. Kept only if (1) the invariants are
    closed under a step taken while the guards hold, (2) every side
    condition a table rewrite left (an index inside its table) follows,
    (3) each matched component is equal under the assumption, and for a
    run match (4) the guards are equal under the invariants."""
    if a.u.kind != "loop" or a.u.guard is None or b.u.guard is None:
        return None
    sig, pairs = best["sig"], dict(best["pairs"])
    dom = doms_for(a, b, sig, pairs, "i64")
    try:
        ga = rename(a.u.guard, sig, {**dom, **{sig[x]: dom.get(sig[x], "i64") for x in free(a.u.guard) if x in sig}})
        gb = masked(b.u.guard, dom, b.typed)
        inv_a = [(rename(x, sig, dom), lo, hi) for x, lo, hi in getattr(a.u, "inv", [])]
        inv_b = [(masked(x, dom, b.typed), lo, hi) for x, lo, hi in getattr(b.u, "inv", [])]
        side = ([(rename(e, sig, dom), lo, hi) for e, lo, hi in getattr(a.u, "side", [])] +
                [(masked(e, dom, b.typed), lo, hi) for e, lo, hi in getattr(b.u, "side", [])])
    except KeyError:
        return None
    if not inv_a and not inv_b:
        return None
    D = conj(*[within(x, lo, hi) for x, lo, hi in inv_a + inv_b])
    DG = conj(D, ga, gb)
    for e, lo, hi in side:
        if not holds(within(e, lo, hi), DG):
            return None
    proofs, terms = {}, {}
    nxt = {}
    for v, (w, _, _) in sorted(pairs.items()):
        try:
            ta = rename(a.u.comps[v], sig, dom)
            tb = masked(b.u.comps[w], dom, b.typed)
        except KeyError:
            continue
        la, lb = ("ite", ("ne", DG, "0"), ta, "0"), ("ite", ("ne", DG, "0"), tb, "0")
        how = exact(la, lb, 20000)
        if how in ("nf", "solver"):
            proofs[v], terms[v] = how, (la, lb)
            nxt[w] = tb
    if not proofs or all(trivial(a.u.comps[v]) for v in proofs):
        return None
    # closed: every invariant holds again after a step under the guards
    for x, lo, hi in inv_b:
        if not set(free(x)) <= set(nxt) or not holds(within(subst_names(x, nxt), lo, hi), DG):
            return None
    for x, lo, hi in inv_a:
        if not set(free(x)) <= set(nxt) or not holds(within(subst_names(x, nxt), lo, hi), DG):
            return None
    guard = exact(("ite", ("ne", D, "0"), ga, "0"), ("ite", ("ne", D, "0"), gb, "0"), 20000)
    guard = guard if guard in ("nf", "solver") else None
    pairs = {v: pairs[v] for v in proofs}
    pre = [f"{sexpr(x)} in [{lo}, {hi}]" for x, lo, hi in inv_b] + ["each step taken while both guards hold"]
    return {"pairs": pairs, "proofs": proofs, "sig": sig, "dom": dom, "guard": guard,
            "terms": terms, "precondition_text": pre, "precondition": []}


def verify_in(a, b, best, uniform, restrict=frozenset(), bytes8=frozenset()):
    sig, pairs = best["sig"], dict(best["pairs"])
    force = bool(restrict) or bool(bytes8)
    proofs, terms = {}, {}
    while True:
        m = set(pairs)
        changed = True
        while changed:
            changed = False
            for v in list(m):
                if not closed(a.u, a.u.comps, m) or not closed(b.u, b.u.comps, {pairs[x][0] for x in m}):
                    st = set(a.u.state)
                    bad = [x for x in m if set(free(a.u.comps[x])) & st - m]
                    st_b = set(b.u.state)
                    mb = {pairs[x][0] for x in m}
                    bad += [x for x in m if set(free(b.u.comps[pairs[x][0]])) & st_b - mb]
                    for x in set(bad):
                        m.discard(x)
                    changed = bool(bad)
                    break
        pairs = {v: pairs[v] for v in m}
        if not pairs or all(trivial(a.u.comps[v]) for v in pairs):
            return None
        dom = doms_for(a, b, sig, pairs, uniform)
        for y in restrict:
            dom[y] = "u63"
        for y in bytes8:
            dom[y] = "u8"
        failed = None
        for v, (w, ma, mb) in sorted(pairs.items()):
            if v in proofs:
                continue
            try:
                ta = rename(a.u.comps[v], sig, dom)
                tb = masked(b.u.comps[w], dom, b.typed and not force)
            except KeyError:
                failed = v
                break
            how = exact(ta, tb)
            if how in ("nf", "solver") and w in restrict:
                # closed: the restricted variable stays below 2^63
                if exact(mask(tb, "u63"), tb) not in ("nf", "solver"):
                    how = "open"
            if how in ("nf", "solver"):
                proofs[v] = how
                terms[v] = (ta, tb)
            else:
                failed = v
                break
        if failed is None:
            break
        pairs.pop(failed)
        proofs, terms = {}, {}
    guard = None
    ga, gb = a.u.guard, b.u.guard
    if a.u.kind == "loop" and ga is not None and gb is not None:
        sa = set(free(ga)) & set(a.u.state)
        sb = set(free(gb)) & set(b.u.state)
        if sa <= set(pairs) and sb <= {pairs[v][0] for v in pairs}:
            try:
                for x in free(ga):
                    if x not in sig:
                        raise KeyError(x)
                gdom = dict(dom)
                for x in free(ga):
                    y = sig[x]
                    gdom.setdefault(y, b.u.types.get(y, "i64") if b.typed else uniform)
                g = exact(rename(ga, sig, gdom), masked(gb, gdom, b.typed and not force))
                guard = g if g in ("nf", "solver") else None
            except KeyError:
                guard = None
    return {"pairs": pairs, "proofs": proofs, "sig": sig, "dom": dom, "guard": guard,
            "terms": {v: terms[v] for v in pairs}, "precondition": sorted(restrict),
            "bytes8": sorted(bytes8)}


def concrete(m, n=200):
    """Independent of the normal form and the solver: both sides of every
    matched component, renamed and masked, agree on n random points."""
    import random
    r = random.Random(0xC0DE)
    bad = 0
    for v, (ta, tb) in m["terms"].items():
        fa, fb = compile_term(ta) if not isinstance(ta, str) else None, compile_term(tb) if not isinstance(tb, str) else None
        vs = sorted(set(free(ta)) | set(free(tb)))
        for i in range(n):
            E = {x: wrapv(r.getrandbits(64)) if i % 2 else r.randrange(-300, 300) for x in vs}
            try:
                va = fa(E) if fa else (wrapv(int(ta)) if is_num(ta) else E[ta])
                vb = fb(E) if fb else (wrapv(int(tb)) if is_num(tb) else E[tb])
            except (KeyError, ZeroDivisionError):
                continue
            if va != vb:
                bad += 1
                break
    return bad


# ------------------------------------------------------------------- driver


def lift_atoms(units, classes):
    """Rename loop result atoms of run classes to the class's own atom."""
    n = 0
    by_uid = {}
    for cid, members in classes.items():
        for uid, sig, vars_ in members:
            by_uid[uid] = (cid, sig, vars_)
    rep_args = {}
    for cid, members in classes.items():
        uid0 = members[0][0]
        u0 = next(u for u in units if u.uid == uid0)
        rep_args[cid] = [x for x in u0.args if x in members[0][2] or x not in u0.state]

    def go(t):
        nonlocal n
        if isinstance(t, str):
            return t
        h, *k = t
        if h in ("call", "pycall") and k[0].startswith("loop#"):
            uid, v = k[0][5:].rsplit(".", 1)
            hit = by_uid.get(uid)
            if hit:
                cid, sig, vars_ = hit
                u = next(x for x in units if x.uid == uid)
                if v in vars_:
                    args = dict(zip(u.args, [go(x) for x in k[1:]]))
                    inv = {sig[x]: x for x in args if x in sig}
                    try:
                        new = [args[inv[y]] for y in rep_args[cid]]
                        n += 1
                        return (h, f"LC{cid}.{sig[v]}", *new)
                    except KeyError:
                        pass
        if h in ("call", "pycall", "idx", "pyidx"):
            return (h, k[0], *[go(x) for x in k[1:]])
        return (h, *[go(x) for x in k])

    for u in units:
        u.comps = {k: go(t) for k, t in u.comps.items()}
        if u.guard is not None:
            u.guard = go(u.guard)
    return n


def match_all(units, kind, log):
    t0 = time.perf_counter()
    us = [u for u in units if u.kind == kind]
    preps = [Prep(u) for u in us]
    index = {}
    for i, p in enumerate(preps):
        for (v, m), (fp, _) in p.fps.items():
            # a typed C component reading bytes keys only where bytes read
            # the same (small values); an untyped one keys in every mode,
            # so it can meet that C component on its own ground
            if v == "@guard" or trivial(p.u.comps[v]) or (p.typed and m != keymode(p, v)):
                continue
            index.setdefault((m, fp), set()).add(i)
    pairs = set()
    for fp, s in index.items():
        if len(s) > 60:
            continue
        for i in s:
            for j in s:
                if i < j:
                    pairs.add((i, j))
    matches = []
    for i, j in sorted(pairs):
        a, b = preps[i], preps[j]
        if a.typed and not b.typed:
            a, b = b, a
        best = search(a, b)
        if best["n"] == 0:
            continue
        r = verify(a, b, best)
        if r is None:
            continue
        whole = (kind == "loop" and set(r["pairs"]) == set(a.keys)
                 and {w for w, _, _ in r["pairs"].values()} == set(b.keys))
        level = "fn" if kind == "fn" else ("run" if r["guard"] else "step")
        matches.append({"a": a.u, "b": b.u, "level": level, "whole_state": whole, **r})
    log[kind + "_s"] = round(time.perf_counter() - t0, 2)
    log[kind + "_candidate_pairs"] = len(pairs)
    return matches


def unconditional(m):
    """A match that holds wherever the two loops' atoms are used: no
    precondition, no byte restriction, and every variable compared on the
    values its own program gives it (64-bit everywhere, or one C type that
    both C loops declare). Only these are lifted into function matching;
    a match under a restriction stays a loop match."""
    if m.get("precondition") or m.get("precondition_text") or m.get("bytes8"):
        return False
    a, b, sig, dom = m["a"], m["b"], m.get("sig", {}), m.get("dom", {})
    inv = {y: x for x, y in sig.items()}
    for y, d in dom.items():
        if d == "i64":
            continue
        if not (a.lang == b.lang == "c" and b.types.get(y) == d and a.types.get(inv.get(y)) == d):
            return False
    return True


def classes_of(matches):
    parent = {}

    def find(x):
        while parent.setdefault(x, x) != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for m in matches:
        if m["level"] == "run" and m["whole_state"] and unconditional(m):
            parent[find(m["a"].uid)] = find(m["b"].uid)
    groups = {}
    for m in matches:
        if m["level"] == "run" and m["whole_state"] and unconditional(m):
            groups.setdefault(find(m["b"].uid), []).append(m)
    out = {}
    for cid, (root, ms) in enumerate(sorted(groups.items())):
        members = {}
        b = ms[0]["b"]
        members[b.uid] = (b.uid, {x: x for x in b.args}, set(b.state))
        for m in ms:
            if m["b"].uid == b.uid:
                members[m["a"].uid] = (m["a"].uid, m["sig"], set(m["pairs"]))
        if len(members) > 1:
            out[cid] = list(members.values())
    return out


def report(m):
    a, b = m["a"], m["b"]
    reads = {a.reads.get(x, x): b.reads.get(y, y) for x, y in m["sig"].items()
             if x in a.reads or y in b.reads}
    from extract import dag_ops
    a_ops = sum(dag_ops(a.comps[v]) for v in m["pairs"])
    b_ops = sum(dag_ops(b.comps[w]) for w, _, _ in m["pairs"].values())
    return {"level": m["level"], "whole_state": m["whole_state"], "guard": m["guard"],
            "a_ops": a_ops, "b_ops": b_ops,
            "a": f"{a.lang} {a.site}", "b": f"{b.lang} {b.site}",
            "matched": {v: w for v, (w, _, _) in m["pairs"].items()},
            "proofs": m["proofs"], "inputs": {x: y for x, y in m["sig"].items()
                                              if not x.startswith("r:") and not y.startswith("r:")},
            "reads": reads, "domains": m["dom"],
            "precondition": [f"{y} < 2^63" for y in m.get("precondition", [])]
            + [f"{b.reads.get(y, y)} < 256 (an input byte)" for y in m.get("bytes8", [])]
            + m.get("precondition_text", [])}


def sched_vars(t, arr, v):
    """Replace arr[v - d] by s{d} and the counter by k."""
    from units import evi
    if isinstance(t, str):
        return "k" if t == v else t
    h, *kk = t
    if h == "idx" and kk[0] == arr:
        d = evi(kk[1], v, 1000)
        if d is None:
            raise KeyError("index")
        return f"s{1000 - d}"
    if h in ("idx", "call", "pycall", "pyidx"):
        return (h, kk[0], *[sched_vars(x, arr, v) for x in kk[1:]])
    return (h, *[sched_vars(x, arr, v) for x in kk])


def check_schedules(units, rows):
    """For a loop match whose reads line up a schedule on one side
    (sched:A[j], built in the loop itself as a ring) with an array on the
    other (B[i], filled by an earlier loop of the same function), prove the
    two schedules have one recurrence: the ring's stored value and the
    fill loop's stored value are equal on every index both define, with
    each earlier entry read as a 32- or 64-bit word as the C type says.
    The entries before the recurrence starts (the message words) line up
    as reads, as SHA-256's do."""
    by = {f"{u.lang} {u.site}": u for u in units}
    n = 0
    for r in rows:
        A, B = by.get(r["a"]), by.get(r["b"])
        if not A or not B:
            continue
        for ra, rb in r["reads"].items():
            sa = getattr(A, "schedule", None)
            if not sa or not ra.startswith(sa["array"] + "["):
                continue
            arr_b = rb.split("[")[0]
            fn_b = B.site.rsplit(".loop", 1)[0]
            fills = [u for u in units if u.lang == B.lang and u.kind == "loop" and u.site.startswith(fn_b + ".loop")
                     and getattr(u, "schedule", None) and u.schedule["orig"] == arr_b
                     and u.schedule["kind"] == "fill" and u.schedule["from"] == sa["from"]
                     and u.schedule["to"] >= sa["to"]]
            if not fills:
                continue
            sb = fills[0].schedule
            dom = getattr(fills[0], "arrays", {}).get(arr_b, "i64")
            try:
                ta = sched_vars(sa["def"], sa["array"], sa["counter"])
                tb = sched_vars(sb["def"], sb["array"], sb["counter"])
            except KeyError:
                continue
            words = {x: dom for x in set(free(ta)) | set(free(tb)) if x != "k"}
            ta = rename(ta, {x: x for x in free(ta)}, words)   # each earlier entry read as a word
            tb = rename(tb, {x: x for x in free(tb)}, words)
            D = within("k", sa["from"], sa["to"] - 1)
            how = exact(("ite", ("ne", D, "0"), ta, "0"), ("ite", ("ne", D, "0"), tb, "0"), 30000)
            closed = holds(("eq", mask(ta, dom), ta), D) if dom != "i64" else True
            r["schedule"] = {"ring": f"{A.lang} {A.site}", "fill": f"{fills[0].lang} {fills[0].site}",
                             "indices": [sa["from"], sa["to"] - 1], "window": sa["window"],
                             "recurrence": how, "ring_words_stay_in": dom if closed else None,
                             "entries_before": f"0..{sa['from'] - 1} line up as reads"}
            if how in ("nf", "solver") and closed:
                n += 1
    return n


def main():
    out = sys.argv[1]
    rest = sys.argv[2:]
    idol = rest[0]
    k = rest.index("--") if "--" in rest else len(rest)
    croots, pyroots = rest[1:k], rest[k + 1:]
    t0 = time.perf_counter()
    units, stats = collect_all(idol, croots, pyroots)
    stats["collect_s"] = round(time.perf_counter() - t0, 2)
    allm = []
    lifted = 0
    for rnd in range(3):
        lm = match_all(units, "loop", stats)
        cls = classes_of(lm)
        n = lift_atoms(units, cls)
        lifted += n
        if rnd == 2 or n == 0:
            break
    allm += lm
    fm = match_all(units, "fn", stats)
    allm += fm
    stats["lifted_atoms"] = lifted
    stats["concrete_disagreements"] = sum(concrete(m) for m in allm)
    rows = [report(m) for m in allm]
    stats["schedules_proved"] = check_schedules(units, rows)
    langs = lambda r: tuple(sorted({r["a"].split()[0], r["b"].split()[0]}))
    stats["matches"] = len(rows)
    for lvl in ("run", "step", "fn"):
        stats[f"{lvl}_matches"] = sum(1 for r in rows if r["level"] == lvl)
    stats["cross_language"] = sum(1 for r in rows if len(langs(r)) > 1)
    stats["by_languages"] = {"+".join(k): sum(1 for r in rows if langs(r) == k) for k in sorted({langs(r) for r in rows})}
    stats["solver_proofs"] = sum(1 for r in rows for p in r["proofs"].values() if p == "solver")
    stats["nf_proofs"] = sum(1 for r in rows for p in r["proofs"].values() if p == "nf")
    stats["loop_classes"] = len(cls)
    stats["conditional_matches"] = sum(1 for r in rows if r["precondition"])
    stats["wall_s"] = round(time.perf_counter() - t0, 2)
    stats["undecided_pairs"] = len(UNDECIDED)
    json.dump({"stats": stats, "matches": rows}, open(out, "w"), indent=1)
    # the undecided pairs, one JSON [a, b] per line, beside the matches:
    # store.py takes them after "--" and tries its normal forms on them
    with open(os.path.splitext(out)[0] + "_undecided.jsonl", "w") as f:
        for a, b in UNDECIDED:
            f.write(json.dumps([a, b]) + "\n")
    print(json.dumps(stats))


if __name__ == "__main__":
    main()
