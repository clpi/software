"""Find cheaper code nobody wrote, and prove it equal.

extract.py can only pick the cheapest form someone already wrote. This
searches for forms nobody wrote. For every subterm of every function and
loop the front ends read (Idol, C and Python), over the 64-bit operators
+ - * neg & | ^ ~ << >>, every term of at most K operators over the
subterm's own inputs and constants is enumerated bottom up, keeping one
term per behaviour on a fixed sample (observational equivalence, as in
enumerative superoptimizers). A subterm whose behaviour matches a
cheaper enumerated term is a candidate; it counts only once the normal
form or the solver proves the two equal for every input.

Inputs are the subterm's maximal pieces outside those operators
(variables, array reads, calls, divisions, comparisons), so a proof over
all values of those pieces holds wherever the subterm occurs. For a C
unit each variable keeps its C type: samples come from that domain and
the proof masks both sides to it, so a mask the type already guarantees
can go. Python units compute over the integers and are skipped.

Rewrites compose bottom up (children first), which congruence makes
sound; every rewritten component is checked again whole, by proof and on
random points of its domain, before it is counted.

Usage: python3 synth.py OUT.json IDOL_LIB C_ROOT ... -- PY_ROOT ...
"""

import collections
import hashlib
import json
import os
import random
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from units import collect_all, mask, sexpr  # noqa: E402
from loops import exact, free, is_num  # noqa: E402

K = 3                                   # operators in an enumerated term
NS = 64                                 # samples per behaviour
# libraries kept built at once. A library is rebuilt the same from its
# inputs and constants (fixed seed), so this changes time, never output.
# One at a time, evicted before the next is built, and with only the
# looked-up keys of its last level kept (Library's wanted): the store rerun
# of Dec 25 ran out at 13.6 GB keeping every key of a 19-leaf library.
MAX_LIBS = 1
# rows evaluated in one block of the last level. Only time and memory: a
# key keeps the first of its cheapest terms in build order, wherever the
# blocks are cut. Lower levels are never cut: their new terms are kept in
# the hash order of their block, which the next level is built in.
BLOCK = int(os.environ.get("SYNTH_BLOCK", 100_000))
UN = ("neg", "~")
COMM = ("+", "*", "&", "|", "^")
NONC = ("-",)
SHIFT = ("<<", ">>")
DIV = ("//", "%")
OPS = set(UN) | set(COMM) | set(NONC) | set(SHIFT) | set(DIV)
# Cost of an operator, in rough cycles of latency on a 64-bit core: a
# division or remainder costs what an integer divide costs (it is the
# operator Idol writes for every shift and mask), a multiply three.
LAT = {"*": 3, "//": 20, "%": 20}
M64 = (1 << 64) - 1


def i64(v):
    v &= M64
    return v - (1 << 64) if v >> 63 else v


def cost(t, weighted=True):
    """Operators evaluated once shared subterms are computed once, each
    weighted by its latency (or counted once each when not weighted)."""
    seen = set()

    def go(u):
        if isinstance(u, str) or u in seen:
            return
        if u[0] in OPS:
            seen.add(u)
        for x in (u[2:] if u[0] in ("idx", "call", "pycall", "pyidx") else u[1:]):
            go(x)

    go(t)
    return sum(LAT.get(u[0], 1) if weighted else 1 for u in seen)


def leaves(t, acc):
    """The subterm's inputs: maximal pieces outside OPS, and constants."""
    if isinstance(t, str):
        if is_num(t):
            acc[1].add(i64(int(t)))
        else:
            acc[0].add(t)
    elif t[0] in OPS:
        for x in t[1:]:
            leaves(x, acc)
    else:
        acc[0].add(t)
    return acc


def apply(op, a, b=None):
    with np.errstate(all="ignore"):
        if op == "+":
            return a + b
        if op == "-":
            return a - b
        if op == "*":
            return a * b
        if op == "&":
            return a & b
        if op == "|":
            return a | b
        if op == "^":
            return a ^ b
        if op == "neg":
            return -a
        if op == "~":
            return ~a
        if op == "<<":
            return np.left_shift(a, b & 63)
        if op == ">>":
            return np.right_shift(a, b & 63)
        if op in DIV:
            # sem.ev: by zero gives 0; otherwise floored, as Idol (the
            # remainder takes the divisor's sign); y = -1 split out so
            # INT64_MIN // -1 wraps instead of overflowing
            m1 = b == -1
            by = np.where((b == 0) | m1, 1, b)
            with np.errstate(over="ignore"):
                q = np.where(m1, np.negative(a), np.floor_divide(a, by))
            r = np.where(m1, 0, np.mod(a, by))
            if op == "%":
                return np.where(b == 0, 0, r)
            return np.where(b == 0, 0, q)
    raise ValueError(op)


def evaluate(t, inputs, memo):
    if t in memo:
        return memo[t]
    if isinstance(t, str) and is_num(t):
        v = np.full(NS, i64(int(t)), dtype=np.int64)
    elif isinstance(t, str) or t[0] not in OPS:
        v = inputs[t]
    else:
        v = apply(t[0], *[evaluate(x, inputs, memo) for x in t[1:]])
    memo[t] = v
    return v


DOMS = {"u8": (0, 255), "u16": (0, 65535), "u32": (0, (1 << 32) - 1),
        "i8": (-128, 127), "i16": (-32768, 32767), "i32": (-(1 << 31), (1 << 31) - 1)}


def samples(dom, rng):
    lo, hi = DOMS.get(dom, (-(1 << 63), (1 << 63) - 1))
    edge = [lo, hi, 0, 1, -1, 2, lo + 1, hi - 1, 255, 256, 65535, 1 << 31, (1 << 32) - 1, 1 << 32]
    edge = [e for e in edge if lo <= e <= hi]
    out = edge + [rng.randint(lo, hi) for _ in range(NS // 2 - len(edge))]
    out += [rng.randint(max(lo, -300), min(hi, 300)) for _ in range(NS - len(out))]
    return np.array([i64(x) for x in out], dtype=np.int64)


_HG = np.random.default_rng(12345)
H1 = _HG.integers(1, 1 << 62, size=NS, dtype=np.int64) * 2 + 1
H2 = _HG.integers(1, 1 << 62, size=NS, dtype=np.int64) * 2 + 1


def _mix(x):
    """splitmix64's finalizer, elementwise on uint64: every input bit moves
    every output bit, so values that differ only in high bits hash apart."""
    x = x ^ (x >> np.uint64(30))
    x = x * np.uint64(0xBF58476D1CE4E5B9)
    x = x ^ (x >> np.uint64(27))
    x = x * np.uint64(0x94D049BB133111EB)
    return x ^ (x >> np.uint64(31))


def hrows(m):
    """Two 64-bit keys per row (a behaviour): each sample is mixed with a
    per-position key and the results summed. A collision could only make
    a candidate, which the proof then rejects. (Until Dec 11 this was a
    linear hash whose multipliers were all one value, so any two
    behaviours with equal sample sums collided and the library kept only
    one of them.)"""
    with np.errstate(all="ignore"):
        u = np.ascontiguousarray(m).view(np.uint64)
        a = _mix(u ^ H1.view(np.uint64)).sum(axis=-1, dtype=np.uint64)
        b = _mix(u + H2.view(np.uint64)).sum(axis=-1, dtype=np.uint64)
        return a.view(np.int64), b.view(np.int64)


def hkey(v):
    a, b = hrows(v[None, :])
    return (int(a[0]), int(b[0]))


class Library:
    """Every term of at most K operators over the inputs and constants,
    one per behaviour, cheapest first. Built a level at a time with whole
    blocks of terms evaluated at once; a term is kept as (op, child, child)
    references and rebuilt only when it is looked up.

    wanted: the behaviour keys that will be looked up, or None for all.
    Every level below the last is kept whole (the next level is built from
    it); the last level, nearly all of a library (5.2 of 5.3 million keys
    for three inputs and sixteen constants), keeps a term only for a wanted
    key and only counts the rest. A wanted key's entry is the one keeping
    every key gives: the same cheapest term, the same ties."""

    def __init__(self, inputs, consts, wanted=None):
        self.wanted = wanted
        self._wh1 = None if wanted is None else np.array(sorted({k[0] for k in wanted}), dtype=np.int64)
        self.best = {}       # key -> (cost, ref)
        self.desc = {}       # ref -> (op, refs...) or leaf name
        self.vals, self.costs, self.refs = [], [], []
        leaf_v, leaf_r = [], []
        for name, v in list(inputs.items()) + [(str(c), np.full(NS, c, dtype=np.int64)) for c in consts]:
            r = ("leaf", name)
            self.desc[r] = name
            leaf_v.append(v)
            leaf_r.append(r)
        self.level(np.array(leaf_v), np.zeros(len(leaf_r), dtype=np.int64), leaf_r)
        cs = {c: np.full(NS, c, dtype=np.int64) for c in consts}
        for k in range(1, K + 1):
            blocks = []
            V, C, Rf = self.vals[k - 1], self.costs[k - 1], self.refs[k - 1]
            # every block is evaluated only when reached (built up front, the
            # shifts and divisions of the level below by every constant took
            # a 19-leaf library's peak from 1.3 GB to 2.6 GB)
            for op in UN:
                blocks.append((lambda V=V, op=op: apply(op, V), C + LAT.get(op, 1), [(op, r) for r in Rf]))
            for c, cv in cs.items():
                ops = (SHIFT if 0 < c < 64 else ()) + (DIV if c > 1 else ())
                for op in ops:
                    blocks.append((lambda V=V, op=op, cv=cv: apply(op, V, cv[None, :]), C + LAT.get(op, 1),
                                   [(op, r, ("leaf", str(c))) for r in Rf]))
            for i in range(k):
                j = k - 1 - i
                A, CA, RA = self.vals[i], self.costs[i], self.refs[i]
                B, CB, RB = self.vals[j], self.costs[j], self.refs[j]
                if len(A) == 0 or len(B) == 0:
                    continue
                step = max(1, BLOCK // len(B)) if k == K else len(A)  # rows per block
                for op in COMM + NONC:
                    if op in COMM and j < i:
                        continue
                    for a0 in range(0, len(A), step):
                        Ac = A[a0:a0 + step]
                        m = (lambda Ac=Ac, B=B, op=op: apply(op, Ac[:, None, :], B[None, :, :]).reshape(-1, NS))
                        cc = (CA[a0:a0 + step, None] + CB[None, :] + LAT.get(op, 1)).reshape(-1)
                        blocks.append((m, cc, (op, RA[a0:a0 + step], RB)))
            self.level_blocks(blocks, keep=k < K)
        if self.wanted is None:
            self.nterms = len(self.best)     # behaviours, one term each

    def level(self, V, C, refs):
        keep_v, keep_c, keep_r = [], [], []
        h1, h2 = hrows(V)
        for n in range(len(refs)):
            key = (int(h1[n]), int(h2[n]))
            old = self.best.get(key)
            if old is None:
                self.best[key] = (int(C[n]), refs[n])
                keep_v.append(V[n])
                keep_c.append(C[n])
                keep_r.append(refs[n])
            elif C[n] < old[0]:
                self.best[key] = (int(C[n]), refs[n])
        self.vals.append(np.array(keep_v).reshape(-1, NS))
        self.costs.append(np.array(keep_c, dtype=np.int64))
        self.refs.append(keep_r)

    def level_blocks(self, blocks, keep=True):
        """keep: whether this level's values are needed to build the next."""
        keep_v, keep_c, keep_r = [], [], []
        only = self.wanted is not None and not keep
        if only:
            pair = np.dtype((np.void, 16))
            below = np.array(list(self.best), dtype=np.int64).reshape(-1, 2)
            seen, nseen = [below.view(pair).ravel()], len(below)
        for m, cc, refs in blocks:
            if callable(m):
                m = m()          # blocks are evaluated only when reached
            if len(m) == 0:
                continue
            h1, h2 = hrows(m)
            # one row per behaviour inside the block, the cheapest
            order = np.lexsort((cc, h2, h1))
            h1o, h2o = h1[order], h2[order]
            first = np.ones(len(order), dtype=bool)
            first[1:] = (h1o[1:] != h1o[:-1]) | (h2o[1:] != h2o[:-1])
            pick = order[first]
            if only:
                # count every behaviour; keep terms only for wanted keys
                seen.append(np.stack([h1o[first], h2o[first]], axis=1).view(pair).ravel())
                nseen += len(pick)
                if nseen > 1 << 24:
                    seen = [np.unique(np.concatenate(seen))]
                    nseen = len(seen[0])
                pick = pick[np.isin(h1[pick], self._wh1)]
            for n in pick:
                key = (int(h1[n]), int(h2[n]))
                if only and key not in self.wanted:
                    continue
                c = int(cc[n])
                old = self.best.get(key)
                if old is not None and old[0] <= c:
                    continue
                if isinstance(refs, tuple):          # a binary block
                    op, RA, RB = refs
                    r = (op, RA[n // len(RB)], RB[n % len(RB)])
                else:
                    r = refs[n]
                self.best[key] = (c, r)
                if old is None and keep:
                    keep_v.append(m[n])
                    keep_c.append(c)
                    keep_r.append(r)
        if only:
            self.nterms = len(np.unique(np.concatenate(seen)))
        self.vals.append(np.array(keep_v).reshape(-1, NS))
        self.costs.append(np.array(keep_c, dtype=np.int64))
        self.refs.append(keep_r)

    def term(self, r):
        if r[0] == "leaf":
            return r[1]
        return (r[0], *[self.term(x) for x in r[1:]])

    def get(self, key):
        hit = self.best.get(key)
        return None if hit is None else (hit[0], self.term(hit[1]))


def subterms(t, acc):
    if isinstance(t, str) or t in acc:
        return acc
    if t[0] in OPS:
        acc.add(t)
    for x in (t[2:] if t[0] in ("idx", "call", "pycall", "pyidx") else t[1:]):
        subterms(x, acc)
    return acc


def replace(t, m):
    if t in m:
        return m[t]
    if isinstance(t, str):
        return t
    h, *k = t
    if h in ("idx", "call"):
        return (h, k[0], *[replace(x, m) for x in k[1:]])
    return (h, *[replace(x, m) for x in k])


def masked_inputs(t, doms):
    return replace(t, {x: mask(x, d) for x, d in doms.items() if isinstance(x, str) and d != "i64"})


class Synth:
    def __init__(self):
        self.libs = collections.OrderedDict()  # the few most recent libraries
        self.built = set()  # libraries counted in stats, each once
        self.found = []     # every candidate, before its proof
        self.proved = {}   # (subterm, doms) -> (candidate or None, how)
        self.stats = {"subterms": 0, "candidates": 0, "nf": 0, "solver": 0, "differ": 0,
                      "unknown": 0, "libraries": 0, "library_terms": 0}

    def plan(self, s, doms):
        """The library a subterm needs, and how to read it there; None when
        the subterm is outside the search (too many inputs or too big)."""
        ins, cs = leaves(s, (set(), set()))
        c0 = cost(s)
        if not (1 <= len(ins) <= 3 and c0 >= 2 and len(cs) <= 6 and cost(s, False) <= 40):
            return None
        ins = sorted(ins, key=repr)
        names = {x: f"x{i}" for i, x in enumerate(ins)}
        idoms = {f"x{i}": (doms.get(x, "i64") if isinstance(x, str) else "i64") for i, x in enumerate(ins)}
        # the subterm's constants, and the shift and mask that stand for
        # each power-of-two divisor in it
        more = set()
        for c in cs:
            if c > 1 and c & (c - 1) == 0:
                more |= {c.bit_length() - 1, c - 1}
        consts = tuple(sorted(cs | more | {0, 1, -1}))
        lk = (tuple(sorted(idoms.items())), consts)
        return lk, ins, names, c0

    @staticmethod
    def inputs(lk):
        rng = random.Random(0x5EED)
        return {n: samples(d, rng) for n, d in lk[0]}

    @staticmethod
    def behaviour(s, plan, vals):
        lk, ins, names, c0 = plan
        return hkey(evaluate(s, {x: vals[names[x]] for x in ins}, {}))

    def library(self, lk, wanted):
        """The library for lk holding at least the wanted keys. One built
        for other keys is built again (time, never output)."""
        lib = self.libs.get(lk)
        if lib is not None and wanted <= lib.wanted:
            self.libs.move_to_end(lk)
            return lib
        self.libs.pop(lk, None)
        while len(self.libs) >= MAX_LIBS:      # never two built at once
            self.libs.popitem(last=False)
        vals = self.inputs(lk)
        lib = Library(vals, list(lk[1]), wanted=set(wanted))
        lib.inputs = vals
        self.libs[lk] = lib
        if lk not in self.built:
            self.built.add(lk)
            self.stats["libraries"] += 1
            self.stats["library_terms"] += lib.nterms
        return lib

    def resolve(self, key, s, doms, plan, hk=None):
        self.stats["subterms"] += 1
        res = (None, None)
        if plan is not None:
            lk, ins, names, c0 = plan
            if hk is None:
                hk = self.behaviour(s, plan, self.inputs(lk))
            lib = self.library(lk, {hk})
            hit = lib.get(hk)
            if hit is not None:
                cand = replace(hit[1], {n: x for x, n in names.items()})
                if cost(cand) < c0:
                    self.stats["candidates"] += 1
                    d = {x: doms.get(x, "i64") for x in ins if isinstance(x, str)}
                    how = exact(masked_inputs(s, d), masked_inputs(cand, d), 10000)
                    self.stats[how] += 1
                    self.found.append({"subterm": sexpr(s), "doms": {x: v for x, v in sorted(d.items()) if v != "i64"},
                                       "candidate": sexpr(cand), "proof": how})
                    if how in ("nf", "solver"):
                        res = (cand, how)
        self.proved[key] = res
        return res

    def prepare(self, jobs):
        """Resolve many subterms at once, grouped by the library each needs,
        so every library is built once."""
        groups = {}
        for s, doms in jobs:
            key = (s, tuple(sorted(doms.items())))
            if key in self.proved:
                continue
            pl = self.plan(s, doms)
            if pl is None:
                self.proved[key] = (None, None)
                self.stats["subterms"] += 1
                continue
            groups.setdefault(pl[0], {})[key] = (s, doms, pl)
        for lk in sorted(groups, key=repr):
            vals = self.inputs(lk)
            hks = {key: self.behaviour(s, pl, vals) for key, (s, doms, pl) in groups[lk].items()}
            self.library(lk, set(hks.values()))
            for key, (s, doms, pl) in groups[lk].items():
                self.resolve(key, s, doms, pl, hks[key])

    def best_for(self, s, doms):
        key = (s, tuple(sorted(doms.items())))
        if key in self.proved:
            return self.proved[key]
        return self.resolve(key, s, doms, self.plan(s, doms))

    def rewrite(self, t, doms, log):
        if isinstance(t, str):
            return t
        h, *k = t
        if h in ("idx", "call"):
            return (h, k[0], *[self.rewrite(x, doms, log) for x in k[1:]])
        t2 = (h, *[self.rewrite(x, doms, log) for x in k])
        if h not in OPS:
            return t2
        cand, how = self.best_for(t2, doms)
        if cand is not None:
            log.append({"from": sexpr(t2), "to": sexpr(cand), "ops": [cost(t2), cost(cand)], "proof": how})
            return cand
        return t2


def concrete(a, b, doms, n=300):
    import random as R
    from loops import compile_term, wrapv
    r = R.Random(0xC0DE)
    vs = sorted(set(free(a)) | set(free(b)))
    fa = compile_term(a) if not isinstance(a, str) else None
    fb = compile_term(b) if not isinstance(b, str) else None
    for i in range(n):
        E = {}
        for x in vs:
            lo, hi = DOMS.get(doms.get(x, "i64"), (-(1 << 63), (1 << 63) - 1))
            E[x] = wrapv(r.randint(lo, hi) if i % 2 else r.randint(max(lo, -300), min(hi, 300)))
        try:
            va = fa(E) if fa else (wrapv(int(a)) if is_num(a) else E[a])
            vb = fb(E) if fb else (wrapv(int(b)) if is_num(b) else E[b])
        except (KeyError, ZeroDivisionError):
            continue
        if va != vb:
            return False
    return True


def main():
    out = sys.argv[1]
    args = sys.argv[2:]
    cut = args.index("--") if "--" in args else len(args)
    idol, c_roots, py_roots = args[0], args[1:cut], args[cut + 1:]
    t0 = time.time()
    units, cstats = collect_all(idol, c_roots, py_roots)
    sy = Synth()
    jobs = []
    for u in units:
        if u.lang == "py":
            continue
        doms = dict(u.types) if u.lang == "c" else {}
        for t in u.comps.values():
            if not isinstance(t, str):
                jobs += [(x, doms) for x in subterms(t, set())]
    sy.prepare(jobs)
    rows, before, after, comps, changed, recheck_bad, whole = [], 0, 0, 0, 0, 0, {}
    ops_before = ops_after = 0
    by_lang = {}
    for u in units:
        if u.lang == "py":
            continue
        doms = dict(u.types) if u.lang == "c" else {}
        for name, t in sorted(u.comps.items()):
            if isinstance(t, str):
                continue
            comps += 1
            log = []
            t2 = sy.rewrite(t, doms, log)
            for _ in range(3):  # a candidate's own pieces may have cheaper forms
                t3 = sy.rewrite(t2, doms, log)
                if t3 == t2:
                    break
                t2 = t3
            c1, c2 = cost(t), cost(t2)
            before += c1
            after += c2
            ops_before += cost(t, False)
            ops_after += cost(t2, False)
            if c2 < c1:
                d = {x: doms.get(x, "i64") for x in free(t)}
                how = exact(masked_inputs(t, d), masked_inputs(t2, d), 20000)
                ok = concrete(masked_inputs(t, d), masked_inputs(t2, d), d)
                whole[how] = whole.get(how, 0) + 1
                if not ok or how not in ("nf", "solver"):
                    recheck_bad += 0 if ok else 1
                    after += c1 - c2
                    ops_after += cost(t, False) - cost(t2, False)
                    continue
                changed += 1
                bl = by_lang.setdefault(u.lang, [0, 0, 0])
                bl[0] += 1
                bl[1] += c1 - c2
                bl[2] += cost(t, False) - cost(t2, False)
                rows.append({"site": f"{u.lang} {u.site}:{name}", "cycles": [c1, c2],
                             "ops": [cost(t, False), cost(t2, False)], "whole_proof": how,
                             "before": sexpr(t), "after": sexpr(t2), "steps": log})
    rows.sort(key=lambda r: r["cycles"][1] - r["cycles"][0])
    res = {"stats": {**{k: v for k, v in cstats.items() if not k.endswith("_s")},
                     "K": K, "samples": NS, "components": comps, "components_rewritten": changed,
                     "cycles_before": before, "cycles_after": after, "cycles_saved": before - after,
                     "ops_before": ops_before, "ops_after": ops_after, "ops_saved": ops_before - ops_after,
                     "by_language": {k: {"components": v[0], "cycles_saved": v[1], "ops_saved": v[2]}
                                     for k, v in by_lang.items()},
                     "whole_proofs": whole, "concrete_disagreements": recheck_bad,
                     **sy.stats, "wall_s": round(time.time() - t0, 2)},
           "rewrites": rows,
           # every candidate the search found, before and with its proof:
           # what clear/synth_main.id's search must find again
           "candidates": sorted(sy.found, key=lambda c: (c["subterm"], sorted(c["doms"].items())))}
    json.dump(res, open(out, "w"), indent=1)
    print(json.dumps(res["stats"]))


if __name__ == "__main__":
    main()
