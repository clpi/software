"""Constant tables as functions of their index.

A loop that reads a precomputed table and a loop that computes the same
value bit by bit cannot meet on the graph while the table is an opaque
array. This module

1. runs an Idol file's top-level table definitions (tab = build()) with
   a small concrete interpreter of the statement language, giving every
   entry of the table;
2. looks, across all three languages, for a unit whose value has one
   free input and reproduces the whole table: entry i equals f(i - k)
   for every index of the table. That check visits every index, so it
   is a proof, not a sample;
3. replaces each read tab[e] whose index the range analysis puts inside
   the table by f(e - k). The read and the term are then equal for every
   input, so nothing downstream needs to know a table was there.

A table no unit reproduces is left as it was.
"""

import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))
from units import (ASG, IDEF, Unsupported, iblock, idol_defs, is_num,  # noqa: E402
                   names, sexpr)
from nf import zrange  # noqa: E402

M64 = (1 << 64) - 1


def wrap(v):
    v &= M64
    return v - (1 << 64) if v >> 63 else v


class Ret(Exception):
    def __init__(self, v):
        self.v = v


class Budget(Exception):
    pass


class IdolRun:
    """Concrete semantics of the statement language, with tables."""

    def __init__(self, defs, budget=3_000_000):
        self.defs, self.glob, self.left = defs, {}, budget

    def tick(self):
        self.left -= 1
        if self.left < 0:
            raise Budget()

    def call(self, name, args):
        if name not in self.defs:
            raise Unsupported("call " + name)
        params, stmts = self.defs[name]
        if len(params) != len(args):
            raise Unsupported("arity")
        env = dict(zip(params, args))
        try:
            return self.block(stmts, env, True)
        except Ret as r:
            return r.v

    def block(self, stmts, env, top):
        for n, s in enumerate(stmts):
            self.tick()
            k = s[0]
            if k == "assign":
                env[s[1]] = self.ev(s[2], env)
            elif k == "store":
                t = self.table(s[1], env)
                t[self.int(self.ev(s[2], env))] = self.ev(s[3], env)
            elif k == "loop":
                while self.ev(s[1], env) != 0:
                    self.tick()
                    self.block(s[2], env, False)
            elif k == "if":
                self.block(s[2] if self.ev(s[1], env) != 0 else s[3], env, False)
            elif k == "return":
                raise Ret(self.ev(s[1], env))
            elif k == "expr":
                v = self.ev(s[1], env)
                if top and n == len(stmts) - 1:
                    return v
            else:
                raise Unsupported(k)
        return None

    def table(self, name, env):
        t = env.get(name, self.glob.get(name))
        if not isinstance(t, dict):
            raise Unsupported("not a table")
        return t

    def int(self, v):
        if not isinstance(v, int):
            raise Unsupported("not an integer")
        return v

    def ev(self, e, env):
        self.tick()
        if isinstance(e, str):
            if is_num(e):
                return wrap(int(e))
            if e in env:
                return env[e]
            if e in self.glob:
                return self.glob[e]
            raise Unsupported("name " + e)
        h, *k = e
        if h == "newtable":
            return {}
        if h == "idx":
            t = self.table(k[0], env)
            return t.get(self.int(self.ev(k[1], env)), 0)
        if h == "call":
            return self.call(k[0], [self.ev(x, env) for x in k[1:]])
        if h == "ite":
            return self.ev(k[1], env) if self.ev(k[0], env) != 0 else self.ev(k[2], env)
        a = [self.int(self.ev(x, env)) for x in k]
        if h == "+":
            return wrap(a[0] + a[1])
        if h == "-":
            return wrap(a[0] - a[1])
        if h == "*":
            return wrap(a[0] * a[1])
        if h == "neg":
            return wrap(-a[0])
        if h == "~":
            return wrap(~a[0])
        if h == "&":
            return wrap(a[0] & a[1])
        if h == "|":
            return wrap(a[0] | a[1])
        if h == "^":
            return wrap(a[0] ^ a[1])
        if h == "<<":
            return wrap(a[0] << (a[1] & 63))
        if h == ">>":
            return a[0] >> (a[1] & 63)
        if h in ("//", "%"):
            x, y = a
            if y == 0:
                return 0
            # Idol floors (docs/rulings.md): r has the sign of y
            return x % y if h == "%" else wrap(x // y)
        cmp = {"lt": lambda x, y: x < y, "le": lambda x, y: x <= y,
               "eq": lambda x, y: x == y, "ne": lambda x, y: x != y}
        if h in cmp:
            return int(cmp[h](a[0], a[1]))
        raise Unsupported(h)


def idol_tables(path):
    """Every top-level table of one Idol file, as {name: {index: value}}."""
    text = open(path, encoding="utf-8", errors="replace").read()
    defs = {}
    for name, params, lines in idol_defs(text):
        if lines:
            defs[name] = (params, iblock(lines, 0, lines[0][0])[0])
    run = IdolRun(defs)
    out = {}
    for raw in text.split("\n"):
        if not raw or raw[0] in " #" or IDEF.match(raw):
            continue
        m = ASG.match(raw.strip())
        if not m or m.group(2):
            continue
        try:
            stmts, _ = iblock([(0, raw.strip())], 0, 0)
            if len(stmts) != 1 or stmts[0][0] != "assign":
                continue
            v = run.ev(stmts[0][2], {})
        except (Unsupported, Budget, Ret, RecursionError, KeyError):
            break  # a later definition may read this one: stop here
        run.glob[m.group(1)] = v
        if isinstance(v, dict) and v and all(isinstance(x, int) for x in v.values()):
            out[m.group(1)] = v
    return out


def dense(t):
    """The entries 1..n of a stream (t[0] = n), or None."""
    n = t.get(0)
    if not isinstance(n, int) or n < 2 or any(i not in t for i in range(1, n + 1)):
        return None
    return [t[i] for i in range(1, n + 1)]


def candidates(units):
    """Terms of one free scalar input, no reads and no calls: each unit
    component and function value that could be a table's generator."""
    seen = {}
    for u in units:
        if u.lang == "py":
            continue
        for k, t in u.comps.items():
            if isinstance(t, str):
                continue
            fv = names(t, set())
            if len(fv) != 1 or has_opaque(t):
                continue
            (v,) = fv
            key = sexpr(t)
            if key not in seen:
                seen[key] = (t, v, f"{u.lang} {u.site}:{k}")
    return list(seen.values())


def has_opaque(t):
    if isinstance(t, str):
        return False
    if t[0] in ("idx", "call", "pycall", "pyidx", "py", "pyite"):
        return True
    return any(has_opaque(x) for x in t[1:])


def subst_var(t, v, r):
    if isinstance(t, str):
        return r if t == v else t
    return (t[0], *[subst_var(x, v, r) for x in t[1:]])


def generator(vals, cands):
    """A candidate f and offset k with vals[i - 1] == f(i - k) for every
    index i = 1..n of the table, checked at every index."""
    from loops import compile_term
    from sem import wrap as w
    for t, v, site in cands:
        try:
            f = compile_term(t)
        except Exception:
            continue
        for k in (1, 0):
            try:
                if all(f({v: w(i - k)}) == x for i, x in enumerate(vals, 1)):
                    return t, v, k, site
            except Exception:
                break
    return None


def rewrite_reads(t, gens, hits, side=None, lo=1):
    """Replace tab[e] by f(e - k) wherever e lies inside the table (indices
    lo..lo+n-1). With side given, a read whose index the range analysis
    cannot place is rewritten too, and its range is recorded as a side
    condition that a match must then prove from the loop's invariants."""
    if isinstance(t, str):
        return t
    h, *k = t
    if h == "idx" and k[0] in gens:
        e = rewrite_reads(k[1], gens, hits, side, lo)
        f, v, off, n = gens[k[0]]
        r = zrange(e)
        inside = r is not None and lo <= r[0] and r[1] <= lo + n - 1
        if inside or side is not None:
            if not inside:
                side.append((e, lo, lo + n - 1))
            hits.append(k[0])
            arg = ("-", e, str(off)) if off else e
            return subst_var(f, v, arg)
        return (h, k[0], e)
    if h in ("idx", "call", "pycall", "pyidx"):
        return (h, k[0], *[rewrite_reads(x, gens, hits, side, lo) for x in k[1:]])
    return (h, *[rewrite_reads(x, gens, hits, side, lo) for x in k])


def apply_c_tables(units, cands, log):
    """C constant arrays: entry j is f(j) for a generator f, checked at
    every index; reads are rewritten with their range as a side condition
    unless the range analysis already places them."""
    by_file = {}
    for u in units:
        if u.lang == "c" and getattr(u, "ctables", None):
            by_file.setdefault(u.site.split(":")[0], (u.ctables, []))[1].append(u)
    for rel, (tabs, us) in sorted(by_file.items()):
        gens = {}
        for name, vals in sorted(tabs.items()):
            if len(vals) < 8:
                continue  # a short table fits too many functions by chance
            g = generator(vals, cands)
            entry = {"file": rel, "table": name, "entries": len(vals), "generator": None}
            if g:
                f, v, off, site = g
                if off == 1:   # vals[j] = f(j): C indexes from 0
                    gens[name] = (f, v, 0, len(vals))
                    entry.update(generator=site, offset=0, term=sexpr(f)[:200])
            log.append(entry)
        if not gens:
            continue
        for u in us:
            hits, side = [], []
            u.comps = {k: rewrite_reads(t, gens, hits, side, 0) for k, t in u.comps.items()}
            if getattr(u, "guard", None) is not None:
                u.guard = rewrite_reads(u.guard, gens, hits, side, 0)
            u.side = side
            for e in log:
                if e["file"] == rel and e["table"] in hits:
                    e["reads_rewritten"] = e.get("reads_rewritten", 0) + hits.count(e["table"])


def apply_tables(units, idol_root, log):
    """Find generators for every Idol top-level table and C constant array
    and rewrite reads."""
    cands = candidates(units)
    apply_c_tables(units, cands, log)
    if not idol_root:
        return
    by_file = {}
    for u in units:
        if u.lang == "idol":
            by_file.setdefault(u.site.split(":")[0], []).append(u)
    base = os.path.dirname(idol_root.rstrip("/"))
    for rel, us in sorted(by_file.items()):
        path = os.path.join(base, rel)
        if not os.path.exists(path):
            continue
        try:
            tabs = idol_tables(path)
        except Exception:
            continue
        gens = {}
        for name, t in tabs.items():
            vals = dense(t)
            if not vals or len(vals) < 8:
                continue
            g = generator(vals, cands)
            entry = {"file": rel, "table": name, "entries": len(vals), "generator": None}
            if g:
                f, v, off, site = g
                gens[name] = (f, v, off, len(vals))
                entry.update(generator=site, offset=off, term=sexpr(f)[:200])
            log.append(entry)
        if not gens:
            continue
        for u in us:
            hits = []
            u.comps = {k: rewrite_reads(t, gens, hits) for k, t in u.comps.items()}
            if getattr(u, "guard", None) is not None:
                u.guard = rewrite_reads(u.guard, gens, hits)
            if hits:
                for e in log:
                    if e["file"] == rel and e["table"] in hits:
                        e.setdefault("reads_rewritten", 0)
                        e["reads_rewritten"] += hits.count(e["table"])
