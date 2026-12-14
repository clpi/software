"""Units: whole functions and whole loops, from Idol, C and Python, on
the one term language of sem.py.

Each front end turns source into a small statement language (assign,
store, if, loop, return, effect, stop); one symbolic executor runs it.

  - A function gives a unit whose component is its return value, a term
    over its parameters.
  - A loop gives a unit whose components are the next value of every
    variable its body assigns, terms over the values at the top of the
    body, plus its guard. Its state is the assigned variables the body
    or guard reads. After the loop, each assigned variable is the atom
    (call loop#ID.v inits...), so the enclosing function stays a term.
  - Ifs run both branches and merge with (ite c a b). Small pure helper
    functions are inlined. Reading an array the unit stores to makes the
    reading component impure; impure components are dropped.
  - Every array read arr[i] becomes a read input r:arr:H, with its text
    kept in Unit.reads: two units can then match although one indexes
    from 1 and the other from 0, and the correspondence of the reads is
    reported with the match as its qualification.

C values are read under their types: an unsigned w-bit value is masked
to w bits after every operator that can leave the range, a signed 32-bit
value read from storage is sign-extended, and signed arithmetic is the
mathematical one (exact for every execution C defines, since signed
overflow is undefined). Idol terms are 64-bit; Python terms are wrapped
as (py t), the 64-bit observer of an integer expression.

Usage: from units import collect_all; units = collect_all(idol, c_roots, py_roots)
"""

import ast
import hashlib
import os
import re
import subprocess
import zlib

M32 = str((1 << 32) - 1)


class Unit:
    def __init__(self, lang, site, kind):
        self.lang, self.site, self.kind = lang, site, kind
        self.comps, self.state, self.guard = {}, [], None
        self.reads, self.types, self.uid = {}, {}, None
        self.args = []          # loop: the inputs its atom takes, in order

    def __repr__(self):
        return f"Unit({self.lang} {self.kind} {self.site} {list(self.comps)})"


class Unsupported(Exception):
    pass


IMPURE = ("impure",)
ITE = {"idol": "ite", "c": "ite", "inl": "ite", "py": "pyite"}


def is_num(t):
    return isinstance(t, str) and t.lstrip("-").isdigit()


def sexpr(t):
    if isinstance(t, str):
        return t
    h, *k = t
    if h in ("idx", "call", "pycall", "pyidx"):
        return "(" + h + " " + k[0] + "".join(" " + sexpr(x) for x in k[1:]) + ")"
    return "(" + h + "".join(" " + sexpr(x) for x in k) + ")"


def size(t):
    if isinstance(t, str):
        return 1
    h, *k = t
    return 1 + sum(size(x) for x in (k[1:] if h in ("idx", "call", "pycall", "pyidx") else k))


def impure(t):
    if t == IMPURE:
        return True
    if isinstance(t, str):
        return False
    return any(impure(x) for x in t[1:])


def mask(t, dom):
    """The value t takes when stored in a variable of domain dom."""
    if dom in ("u8", "u16", "u32", "u63"):
        return ("&", t, str((1 << int(dom[1:])) - 1))
    if dom == "i32":
        return ("-", ("^", ("&", t, M32), "2147483648"), "2147483648")
    if dom in ("i8", "i16"):
        w = int(dom[1:])
        return ("-", ("^", ("&", t, str((1 << w) - 1)), str(1 << (w - 1))), str(1 << (w - 1)))
    return t


# ---------------------------------------------------------------- executor


class Ctx:
    def __init__(self, lang, site, out, inline, stored=()):
        self.lang, self.site, self.out, self.inline = lang, site, out, inline
        self.stored = set(stored)
        self.nloop = 0


def subst(e, env, ctx):
    if isinstance(e, str):
        if is_num(e):
            return e
        return env.get(e, e)
    h, *k = e
    if h in ("idx", "pyidx"):
        if k[0] in ctx.stored or env.get(k[0], k[0]) != k[0]:
            return IMPURE
        i = subst(k[1], env, ctx)
        return IMPURE if impure(i) else (h, k[0], i)
    if h in ("call", "pycall"):
        args = [subst(x, env, ctx) for x in k[1:]]
        if any(impure(a) for a in args):
            return IMPURE
        f = ctx.inline.get(k[0])
        if f is not None:
            return f(args)
        return (h, k[0], *args)
    if h == "py":
        r = subst(k[0], env, ctx)
        return IMPURE if impure(r) else ("py", r)
    if h == "newtable":
        return IMPURE  # a fresh table is no value a unit can name
    args = [subst(x, env, ctx) for x in k]
    if any(impure(a) for a in args):
        return IMPURE
    if h in ("ite", "pyite"):
        return mk_ite(h, *args)
    return (h, *args)


BOOL = ("ne", "eq", "lt", "le", "ult")


def mk_ite(h, c, a, b):
    """(ite c (x ^ k) x) is x ^ (k & -c) when c is 0 or 1: the select a bit
    loop makes each step names x once, not twice, so eight unrolled steps
    stay a small term instead of one that triples at every step."""
    if a == b:
        return a
    if isinstance(c, tuple) and (c[0] in BOOL or c[0].startswith("pycmp")):
        if isinstance(a, tuple) and a[0] == "^" and len(a) == 3 and (a[1] == b or a[2] == b):
            k = a[2] if a[1] == b else a[1]
            return ("^", b, ("&", k, ("neg", c)))
        if isinstance(b, tuple) and b[0] == "^" and len(b) == 3 and (b[1] == a or b[2] == a):
            k = b[2] if b[1] == a else b[1]
            return ("^", a, ("&", k, ("neg", ("-", "1", c))))
    return (h, c, a, b)


def assigned(stmts, out):
    for s in stmts:
        if s[0] == "assign":
            out.append(s[1])
        elif s[0] == "if":
            assigned(s[2], out)
            assigned(s[3], out)
        elif s[0] == "loop":
            assigned(s[2], out)
    return out


def stores(stmts, out):
    for s in stmts:
        if s[0] == "store":
            out.add(s[1])
        elif s[0] == "effect":
            out.update(a for a in s[2] if isinstance(a, str) and not is_num(a))
        elif s[0] == "if":
            stores(s[2], out)
            stores(s[3], out)
        elif s[0] == "loop":
            stores(s[2], out)
    return out


def names(t, out):
    """Free names of a term: scalar inputs and array names."""
    if isinstance(t, str):
        if not is_num(t):
            out.add(t)
        return out
    h, *k = t
    if h in ("idx", "pyidx"):
        out.add(k[0])
        names(k[1], out)
    elif h in ("call", "pycall"):
        for x in k[1:]:
            names(x, out)
    else:
        for x in k:
            names(x, out)
    return out


def run(stmts, env, ctx):
    """Execute; return (finished, returned term or None)."""
    for n, s in enumerate(stmts):
        kind = s[0]
        if kind == "if" and returns(s[2]) != returns(s[3]):
            # if c: ... return x ; rest  ==>  ite(c, x, value of rest)
            c = subst(s[1], env, ctx)
            ret_branch, other = (s[2], s[3]) if returns(s[2]) else (s[3], s[2])
            e1 = dict(env)
            f1, r1 = run(ret_branch, e1, ctx)
            e2 = dict(env)
            f2, r2 = run(list(other) + list(stmts[n + 1:]), e2, ctx)
            if not (f1 and f2) or r1 is None or r2 is None or impure(c):
                return False, None
            if not returns(s[2]):
                r1, r2 = r2, r1
            return True, (r1 if r1 == r2 else (ITE[ctx.lang], c, r1, r2))
        if kind == "assign":
            env[s[1]] = subst(s[2], env, ctx)
        elif kind == "store":
            ctx.stored.add(s[1])
        elif kind == "effect":
            for a in s[2]:
                if isinstance(a, str) and not is_num(a):
                    ctx.stored.add(a)
        elif kind == "if":
            c = subst(s[1], env, ctx)
            e1, e2 = dict(env), dict(env)
            # stores in either branch may run, so ctx.stored keeps the union
            f1, r1 = run(s[2], e1, ctx)
            f2, r2 = run(s[3], e2, ctx)
            if not (f1 and f2):
                return False, None
            if (r1 is None) != (r2 is None):
                return False, None
            for v in set(e1) | set(e2):
                a, b = e1.get(v, v), e2.get(v, v)
                env[v] = a if a == b else (IMPURE if impure(c) else mk_ite(ITE[ctx.lang], c, a, b))
            if r1 is not None:
                return True, (r1 if r1 == r2 else (IMPURE if impure(c) else (ITE[ctx.lang], c, r1, r2)))
        elif kind == "loop":
            loop(s, env, ctx)
        elif kind == "return":
            return True, subst(s[1], env, ctx)
        else:  # stop
            return False, None
    return True, None


def returns(stmts):
    """Every path through stmts ends in a return."""
    for s in stmts:
        if s[0] == "return":
            return True
        if s[0] == "if" and returns(s[2]) and returns(s[3]):
            return True
    return False


UNROLL = 64        # iterations a constant-bound loop is unrolled to
TREE = 60000       # largest unrolled term, counted as a tree (its DAG is far smaller)


def fold(t, lang):
    """A term with no free names is the constant it evaluates to."""
    if isinstance(t, str) or names(t, set()):
        return t
    from sem import ev, evz
    try:
        v = evz(t, {}, [0]) if lang == "py" else ev(t, {}, [0])
    except Exception:
        return t
    return str(v)


def dsize(t, seen):
    """Distinct nodes: the size once equal subterms are counted once."""
    if isinstance(t, str) or t in seen:
        return 0
    seen.add(t)
    return 1 + sum(dsize(x, seen) for x in t[1:])


def tsize(t, memo):
    if isinstance(t, str):
        return 1
    k = id(t)
    if k not in memo:
        memo[k] = 1 + sum(tsize(x, memo) for x in t[1:])
    return memo[k]


def unroll(cond, body, env, ctx, asg):
    """A loop whose guard is decided by constants at every step (for k = 0
    while k < 8) is the same as its body written out that many times. Its
    values are then terms of the loop's inputs, not a loop atom, so a
    table-free bit loop meets the code that unrolls it by hand."""
    if stores(body, set()):
        return None
    e = dict(env)
    dummy = Ctx(ctx.lang, ctx.site + ".unrolled", [], ctx.inline, ctx.stored)
    for _ in range(UNROLL + 1):
        g = fold(subst(cond, e, dummy), ctx.lang)
        if not is_num(g):
            return None
        if int(g) == 0:
            return {v: e.get(v, v) for v in asg}
        ok, r = run(body, e, dummy)
        if not ok or r is not None:
            return None
        memo = {}
        for v in asg:
            if v in e:
                e[v] = fold(e[v], ctx.lang)
                if impure(e[v]) or tsize(e[v], memo) > TREE:
                    return None
    return None


def counters(comps, guard, env, lang):
    """Counter invariants: a variable that starts at a constant, steps by
    one and is guarded by var < N stays in [start, N] on every iteration
    the loop makes; each is (the variable's value as read, start, N)."""
    out = []
    if impure(guard) or not isinstance(guard, tuple):
        return out
    g = guard
    if g[0] == "ne" and g[2] == "0":
        g = g[1]
    if not (isinstance(g, tuple) and g[0] == "lt" and is_num(g[2])):
        return out
    x, n = g[1], int(g[2])
    for v, t in comps.items():
        if not (isinstance(t, tuple) and t[0] == "+" and t[1] == x and t[2] == "1"):
            continue
        if x != v and x != mask(v, "i32"):
            continue
        init = fold(subst(x, {v: env.get(v, v)}, Ctx(lang, "", [], {})), lang)
        if is_num(init) and int(init) <= n:
            out.append((x, int(init), n))
    return out


def counter_of(cond):
    """(name, term as read, bound N) for a guard of the form term < N."""
    g = cond
    if isinstance(g, tuple) and g[0] == "ne" and g[2] == "0":
        g = g[1]
    if isinstance(g, tuple) and g[0] == "lt" and is_num(g[2]):
        fv = names(g[1], set())
        if len(fv) == 1:
            return next(iter(fv)), g[1], int(g[2])
    return None


def evi(t, v, x):
    from sem import ev
    try:
        return ev(t, {v: x}, [0])
    except Exception:
        return None


def map_reads(t, A, new, offs):
    """Replace every read A[R] by new[v - d], where offs(R) gives d (or
    raises Unsupported)."""
    if isinstance(t, str):
        return t
    h, *k = t
    if h == "idx" and k[0] == A:
        d, v = offs(k[1])
        return ("idx", new, v if d == 0 else ("-", v, str(d)))
    if h in ("idx", "call", "pycall", "pyidx"):
        return (h, k[0], *[map_reads(x, A, new, offs) for x in k[1:]])
    return (h, *[map_reads(x, A, new, offs) for x in k])


def array_state(cond, body, env, ctx):
    """An array a loop writes, as a schedule S indexed by the counter.

    fill: the loop writes A[v + o] (v the counter); then A[v + o - d] read
      in the loop is S[v - d], S[v] = the stored value.
    ring: the loop writes A[v % L + o] when v >= L (or always); a window
      of the last L entries of S lives in the L slots. Reads inside the
      stored value at slot (v - d) % L + o, 1 <= d <= L, are S[v - d];
      after the store, slot v % L + o holds S[v]. For v < L the slot holds
      the array's initial entry, which is S[v] by definition.
    The window property is `ringwindow` in ../proof/Arrays.lean. Returns
    the rewritten body and the schedule's definition, or None."""
    c = counter_of(cond)
    if not c:
        return None
    v, X, N = c
    if N > 4096:
        return None
    cands = [(k, s) for k, s in enumerate(body) if s[0] == "store"] + \
            [(k, s) for k, s in enumerate(body) if s[0] == "if" and len(s[2]) == 1
             and s[2][0][0] == "store" and not s[3]]
    if len(cands) != 1:
        return None
    k, s = cands[0]
    st = s if s[0] == "store" else s[2][0]
    A, I, val = st[1], st[2], st[3]
    if A in stores(body[:k] + body[k + 1:], set()) or A in assigned(body, []):
        return None
    # the counter must step by exactly one per iteration, as the last
    # statement of the body and nowhere else: the window and fill reads
    # below are computed with the counter's value for the whole body. X is
    # the counter as the guard reads it (C reads it through its type); the
    # bound N <= 4096 keeps X + 1 from wrapping
    last = body[-1] if body else None
    if assigned(body, []).count(v) != 1 or not (
            last and last[0] == "assign" and last[1] == v
            and last[2] in (("+", v, "1"), ("+", "1", v), ("+", X, "1"), ("+", "1", X))):
        return None
    init = fold(subst(v, env, Ctx(ctx.lang, "", [], {})), ctx.lang)
    if not is_num(init):
        return None
    init = int(init)
    js = range(max(init, 0), N)
    o = evi(I, v, init)
    if o is None:
        return None
    new = "sched:" + A
    if all(evi(I, v, j) == j + o - init for j in js):           # fill
        kind, start, o = "fill", init, o - init
        if s[0] != "store":
            return None

        def pre(R):
            ds = {j + o - evi(R, v, j) for j in js} if all(evi(R, v, j) is not None for j in js) else set()
            if len(ds) != 1 or min(ds) < 0:
                raise Unsupported("fill read")
            return ds.pop(), v
        post = pre
    else:
        Ls = sorted({int(x) for x in re.findall(r"\d+", sexpr(I)) if 1 < int(x) <= N})
        L = None
        for cand in Ls:
            oo = evi(I, v, 0)
            if oo is not None and all(evi(I, v, j) == j % cand + oo for j in range(0, N)):
                L, o = cand, oo
                break
        if L is None:
            return None
        kind = "ring"
        if s[0] == "if":
            if not all((evi(s[1], v, j) != 0) == (j >= L) for j in range(0, N)):
                return None
            start = L
        else:
            start = 0
        dom = range(start, N)

        def find(R, choices, rng):
            for d in choices:
                if all(evi(R, v, j) == (j - d) % L + o for j in rng):
                    return d
            raise Unsupported("ring read")

        def pre(R):
            return find(R, range(1, L + 1), dom), v

        def post(R):
            return find(R, [0], range(0, N)), v
    try:
        val2 = map_reads(val, A, new, pre)
        before = [map_reads_stmt(x, A, new, post if kind == "fill" else pre) for x in body[:k]]
        after = [map_reads_stmt(x, A, new, post) for x in body[k + 1:]]
    except Unsupported:
        return None
    body2 = before + [("assign", "__sched", val2)] + after
    return body2, {"array": new, "orig": A, "kind": kind, "from": start, "to": N, "counter": v,
                   "init": init, "window": L if kind == "ring" else None}


def map_reads_stmt(s, A, new, offs):
    k = s[0]
    if k == "assign":
        return ("assign", s[1], map_reads(s[2], A, new, offs))
    if k == "if":
        return ("if", map_reads(s[1], A, new, offs), [map_reads_stmt(x, A, new, offs) for x in s[2]],
                [map_reads_stmt(x, A, new, offs) for x in s[3]])
    if k == "return":
        return ("return", map_reads(s[1], A, new, offs))
    if k == "store":
        return ("store", s[1], map_reads(s[2], A, new, offs), map_reads(s[3], A, new, offs))
    if k == "loop":
        raise Unsupported("nested loop over schedule")
    return s


_LOOPIDS = __import__("itertools").count()


def loop(s, env, ctx):
    _, cond, body = s
    ctx.nloop += 1
    # one counter for every loop in the run, taken before the body is read,
    # so a nested loop can never get its enclosing loop's id
    uid = f"{ctx.lang}{next(_LOOPIDS)}_{ctx.nloop}"
    sched = None
    # arrays the loop writes, read before a schedule replaces their stores:
    # after the loop they are changed whatever form the body takes
    written = stores(body, set())
    try:
        r = array_state(cond, body, env, ctx)
    except (Unsupported, RecursionError):
        r = None
    if r is not None:
        body, sched = r
    asg = sorted(set(assigned(body, [])) - {"__sched"})
    # inside the loop an array is an input unless the body itself stores
    # to it: reads become read inputs, whose correspondence a match states
    inner = Ctx(ctx.lang, f"{ctx.site}.loop{ctx.nloop}", ctx.out, ctx.inline,
                stores(body, set()))
    benv = {}
    finished, returned = run(body, benv, inner)
    if not finished or returned is not None:
        # the body can stop or return part way (break, an early return, a
        # statement not modelled): its environment is not one iteration,
        # so the loop is no unit and its values are opaque
        for v in assigned(body, []):
            env[v] = IMPURE
        ctx.stored |= inner.stored | stores(body, set()) | written
        return
    if sched is not None:
        sched["def"] = benv.get("__sched")
        if sched["def"] is None or impure(sched["def"]):
            sched = None
    comps = {v: benv.get(v, v) for v in asg}
    guard = subst(cond, {}, inner)
    free = set()
    for t in list(comps.values()) + [guard]:
        if not impure(t):
            names(t, free)
    state = [v for v in asg if v in free]
    inputs = sorted(free - set(asg))
    u = Unit(ctx.lang, inner.site, "loop")
    u.uid = uid
    u.inv = counters(comps, guard, env, ctx.lang)
    u.schedule = sched
    u.comps = {v: t for v, t in comps.items() if not impure(t)}
    u.guard = None if impure(guard) else guard
    u.state = state
    u.args = state + inputs
    ctx.out.append(u)
    args = [env.get(x, x) for x in u.args]
    # at the function level an array the function changed before the loop
    # is not the array the loop's atom names
    stale = any(x in ctx.stored for x in inputs)
    done = None if (stale or sched) else unroll(cond, body, env, ctx, asg)
    if done is not None:
        env.update(done)
        ctx.stored |= inner.stored | written
        return
    for v in asg:
        if stale or any(impure(a) for a in args) or v not in u.comps:
            env[v] = IMPURE
        else:
            env[v] = ("pycall" if ctx.lang == "py" else "call", f"loop#{uid}.{v}", *args)
    ctx.stored |= inner.stored | written


# ------------------------------------------------------------------ Idol

ITOK = re.compile(r"\s*(?:(0x[0-9a-fA-F]+|\d+)|([A-Za-z_][A-Za-z_0-9]*)|(//|<<|>>|<=|>=|==|!=|\.\.|[-+*%&|~^<>()\[\],.:]))")
KW = {"and", "or", "not", "true", "false", "nil", "while", "if", "else", "elif", "for", "return"}


def ilex(s):
    out, pos = [], 0
    s = s.rstrip()
    while pos < len(s):
        if s[pos] in "\"'#":
            raise Unsupported("string")
        m = ITOK.match(s, pos)
        if not m or m.end() == pos:
            raise Unsupported(s[pos:])
        pos = m.end()
        if m.group(1):
            out.append(("n", str(int(m.group(1), 16) if m.group(1)[:2].lower() == "0x" else int(m.group(1)))))
        elif m.group(2):
            out.append(("k" if m.group(2) in KW else "i", m.group(2)))
        else:
            out.append(("o", m.group(3)))
    return out


# Lua 5.3 order, which Idol follows: ~ is exclusive or, ^ is power
BINP = [("or",), ("and",), ("<", ">", "<=", ">=", "==", "!="), ("|",), ("~",), ("&",),
        ("<<", ">>"), ("..",), ("+", "-"), ("*", "//", "%")]
IOP = {"+": "+", "-": "-", "*": "*", "//": "//", "%": "%", "|": "|", "~": "^", "&": "&",
       "<<": "<<", ">>": ">>"}


def truth(a):
    return ("ne", a, "0")


def ipow(a, b):
    if is_num(b) and 0 <= int(b) <= 64:
        r = "1"
        for _ in range(int(b)):
            r = a if r == "1" else ("*", r, a)
        return r
    return ("call", "pow", a, b)


class IP:
    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else (None, None)

    def take(self, v=None):
        tok = self.peek()
        if tok[0] is None or (v is not None and tok[1] != v):
            raise Unsupported(f"expected {v}")
        self.i += 1
        return tok

    def expr(self, lvl=0):
        if lvl == len(BINP):
            return self.unary()
        a = self.expr(lvl + 1)
        while self.peek()[1] in BINP[lvl] and self.peek()[0] in ("o", "k"):
            op = self.take()[1]
            b = self.expr(lvl + 1)
            if op == "..":
                raise Unsupported("concat")
            if op == "and":
                a = ("ite", truth(a), truth(b), "0")
            elif op == "or":
                a = ("ite", truth(a), "1", truth(b))
            elif op == "<":
                a = ("lt", a, b)
            elif op == ">":
                a = ("lt", b, a)
            elif op == "<=":
                a = ("le", a, b)
            elif op == ">=":
                a = ("le", b, a)
            elif op == "==":
                a = ("eq", a, b)
            elif op == "!=":
                a = ("ne", a, b)
            else:
                a = (IOP[op], a, b)
        return a

    def unary(self):
        tok = self.peek()
        if tok == ("o", "-"):
            self.take()
            return ("neg", self.unary())
        if tok == ("o", "~"):
            self.take()
            return ("~", self.unary())
        if tok == ("k", "not"):
            self.take()
            return ("eq", self.unary(), "0")
        return self.power()

    def power(self):
        a = self.postfix()
        if self.peek() == ("o", "^"):
            self.take()
            return ipow(a, self.unary())
        return a

    def postfix(self):
        tok = self.take()
        if tok[0] == "n":
            a = tok[1]
        elif tok == ("k", "true"):
            return "1"
        elif tok == ("k", "false"):
            return "0"
        elif tok == ("o", "("):
            a = self.expr()
            self.take(")")
        elif tok[0] == "i":
            a = tok[1]
            while self.peek() == ("o", "."):
                self.take()
                a = a + "." + self.take()[1]
        else:
            raise Unsupported(str(tok))
        while True:
            p = self.peek()
            if p == ("o", "["):
                self.take()
                ix = self.expr()
                self.take("]")
                if not isinstance(a, str) or is_num(a):
                    raise Unsupported("index")
                a = ("idx", a, ix)
            elif p == ("o", "(") and isinstance(a, str) and not is_num(a):
                self.take()
                args = []
                while self.peek() != ("o", ")"):
                    args.append(self.expr())
                    if self.peek() == ("o", ","):
                        self.take()
                self.take(")")
                a = ("call", a, *args)
            elif p == ("o", ":") and isinstance(a, str):
                self.take()
                m = self.take()[1]
                self.take("(")
                args = [a]
                while self.peek() != ("o", ")"):
                    args.append(self.expr())
                    if self.peek() == ("o", ","):
                        self.take()
                self.take(")")
                a = ("call", ":" + m, *args)
            else:
                return a


def iparse(s):
    p = IP(ilex(s))
    e = p.expr()
    if p.peek()[0] is not None:
        raise Unsupported("trailing")
    return e


ASG = re.compile(r"^([A-Za-z_][A-Za-z_0-9.]*)\s*(\[(.*)\])?\s*=\s*(?!=)(.+)$")
FOR = re.compile(r"^for\s+([A-Za-z_]\w*)\s*=\s*(.+)$")


def iblock(lines, i, ind):
    """Statements at indent ind starting at line i; returns (stmts, next)."""
    out = []
    while i < len(lines):
        li, s = lines[i]
        if li < ind:
            break
        if li > ind:
            return out + [("stop",)], len(lines)
        i += 1
        if s.startswith("while "):
            body, i = iblock(lines, i, lines[i][0] if i < len(lines) and lines[i][0] > ind else ind + 1)
            try:
                out.append(("loop", iparse(s[6:]), body))
            except Unsupported:
                out.append(("stop",))
        elif s.startswith("for "):
            body, i = iblock(lines, i, lines[i][0] if i < len(lines) and lines[i][0] > ind else ind + 1)
            m = FOR.match(s)
            try:
                parts = split_commas(m.group(2)) if m else None
                if not parts or len(parts) not in (2, 3):
                    raise Unsupported("for")
                v = m.group(1)
                lo, hi = iparse(parts[0]), iparse(parts[1])
                step = iparse(parts[2]) if len(parts) == 3 else "1"
                if not (is_num(step) and int(step) > 0):
                    raise Unsupported("step")
                out.append(("assign", v, lo))
                out.append(("loop", ("le", v, hi), body + [("assign", v, ("+", v, step))]))
            except Unsupported:
                out.append(("stop",))
        elif s.startswith("if "):
            body, i = iblock(lines, i, lines[i][0] if i < len(lines) and lines[i][0] > ind else ind + 1)
            other = []
            if i < len(lines) and lines[i][0] == ind and lines[i][1] == "else":
                other, i = iblock(lines, i + 1, lines[i + 1][0] if i + 1 < len(lines) and lines[i + 1][0] > ind else ind + 1)
            try:
                out.append(("if", iparse(s[3:]), body, other))
            except Unsupported:
                out.append(("stop",))
        elif s.startswith("return"):
            rest = s[6:].strip()
            try:
                out.append(("return", iparse(rest)) if rest else ("stop",))
            except Unsupported:
                out.append(("stop",))
        else:
            m = ASG.match(s)
            try:
                if m and m.group(1) not in KW:
                    val = ("newtable",) if m.group(4).strip() == "{}" else iparse(m.group(4))
                    if m.group(2):
                        out.append(("store", m.group(1), iparse(m.group(3)), val))
                    elif "." in m.group(1):
                        out.append(("store", m.group(1).split(".")[0], "0", val))
                    else:
                        out.append(("assign", m.group(1), val))
                else:
                    e = iparse(s)
                    out.append(("expr", e))
            except Unsupported:
                out.append(("stop",))
    return out, i


def split_commas(s):
    depth, cur, out = 0, "", []
    for ch in s:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur)
            cur = ""
        else:
            cur += ch
    out.append(cur)
    return [x.strip() for x in out]


def finish_exprs(stmts, inline, top=True):
    """A bare expression is the value when it ends a definition, else an
    effect (a call that may change the arrays it is given)."""
    out = []
    for n, s in enumerate(stmts):
        if s[0] == "expr":
            e = s[1]
            if top and n == len(stmts) - 1:
                out.append(("return", e))
            elif isinstance(e, tuple) and e[0] == "call":
                out.append(("pure",) if e[1] in inline else ("effect", e[1], list(e[2:])))
            else:
                out.append(("pure",))
        elif s[0] == "if":
            out.append(("if", s[1], finish_exprs(s[2], inline, False), finish_exprs(s[3], inline, False)))
        elif s[0] == "loop":
            out.append(("loop", s[1], finish_exprs(s[2], inline, False)))
        else:
            out.append(s)
    return [s for s in out if s[0] != "pure"]


IDEF = re.compile(r"^([A-Za-z_][A-Za-z_0-9]*)\s*=\s*\((.*)\)\s*$")


def idol_defs(text):
    defs, cur = [], None
    for raw in text.split("\n"):
        m = IDEF.match(raw)
        if m:
            cur = (m.group(1), [p.split(":")[0].strip() for p in m.group(2).split(",") if p.strip()], [])
            defs.append(cur)
        elif cur and raw.strip() and not raw.strip().startswith("#"):
            if not raw.startswith(" "):
                cur = None
                continue
            cur[2].append((len(raw) - len(raw.lstrip(" ")), raw.strip()))
    return defs


def make_inliner(params, body, inline, lang="inl", depth=[0]):
    def f(args):
        if depth[0] > 6 or len(args) != len(params):
            raise Unsupported("inline")
        depth[0] += 1
        try:
            ctx = Ctx(lang, "", [], inline)
            env = dict(zip(params, args))
            ok, r = run(body, env, ctx)
            if not ok or r is None or ctx.stored or loop_atom(r):
                # a loop left as an atom would be named after this
                # throwaway context, not after a unit: refuse it
                raise Unsupported("impure helper")
            return r
        finally:
            depth[0] -= 1
    return f


def no_effects(stmts):
    for s in stmts:
        if s[0] == "loop" and no_effects(s[2]):
            continue  # pure if it unrolls; make_inliner refuses it otherwise
        if s[0] in ("loop", "store", "effect", "stop"):
            return False
        if s[0] == "if" and not (no_effects(s[2]) and no_effects(s[3])):
            return False
    return True


def loop_atom(t):
    if isinstance(t, str):
        return False
    if t[0] in ("call", "pycall") and t[1].startswith("loop#"):
        return True
    return any(loop_atom(x) for x in t[1:])


def pure_body(stmts):
    return no_effects(stmts) and returns(stmts)


def qualify(units, qual):
    """A call to a function the file defines (and could not inline) names
    that definition, not just its name: two files that each define their
    own push stay apart unless the two definitions are the same text."""
    def go(t):
        if isinstance(t, str):
            return t
        h, *k = t
        if h in ("call", "pycall"):
            return (h, qual.get(k[0], k[0]), *[go(x) for x in k[1:]])
        if h in ("idx", "pyidx"):
            return (h, k[0], go(k[1]))
        return (h, *[go(x) for x in k])
    for u in units:
        u.comps = {k: go(t) for k, t in u.comps.items()}
        if getattr(u, "guard", None) is not None:
            u.guard = go(u.guard)


def defhash(x):
    return zlib.crc32(repr(x).encode()) & 0xFFFFFFFF


def collect_idol(root, out):
    files = 0
    for d, ds, fs in os.walk(root):
        ds[:] = sorted(x for x in ds if not x.startswith("."))
        for fn in sorted(fs):
            if not fn.endswith(".id"):
                continue
            files += 1
            text = open(os.path.join(d, fn), encoding="utf-8", errors="replace").read()
            rel = os.path.relpath(os.path.join(d, fn), os.path.dirname(root))
            parsed = []
            for name, params, lines in idol_defs(text):
                if not lines:
                    continue
                stmts, _ = iblock(lines, 0, lines[0][0])
                parsed.append((name, params, stmts))
            inline = {}
            for _ in range(3):
                for name, params, stmts in parsed:
                    st = finish_exprs(stmts, inline)
                    if name not in inline and pure_body(st):
                        inline[name] = make_inliner(params, st, inline)
            start = len(out)
            for name, params, stmts in parsed:
                st = finish_exprs(stmts, inline)
                emit_fn("idol", f"{rel}:{name}", params, st, inline, out, {})
            qualify(out[start:], {name: f"{name}@{defhash((params, stmts)):08x}"
                                  for name, params, stmts in parsed if name not in inline})
    return files


def emit_fn(lang, site, params, st, inline, out, types):
    ctx = Ctx(lang, site, out, inline)
    env = {}
    try:
        ok, r = run(st, env, ctx)
    except (Unsupported, RecursionError):
        return
    if r is not None and not impure(r) and not isinstance(r, str):
        u = Unit(lang, site, "fn")
        u.comps = {"return": r}
        u.state = []
        u.types = dict(types)
        u.args = list(params)
        out.append(u)


# ------------------------------------------------------------------ C

CTYPES = {"char": ("i8",), "signed char": ("i8",), "unsigned char": ("u8",), "short": ("i16",),
          "unsigned short": ("u16",), "int": ("i32",), "signed": ("i32",), "unsigned": ("u32",),
          "unsigned int": ("u32",), "long": ("i64",), "unsigned long": ("u64",), "long long": ("i64",),
          "unsigned long long": ("u64",), "uint8_t": ("u8",), "uint16_t": ("u16",), "uint32_t": ("u32",),
          "uint64_t": ("u64",), "int8_t": ("i8",), "int16_t": ("i16",), "int32_t": ("i32",),
          "int64_t": ("i64",), "size_t": ("u64",), "_Bool": ("u8",), "bool": ("u8",)}
RANK = {"i8": 1, "u8": 1, "i16": 2, "u16": 2, "i32": 3, "u32": 3, "i64": 4, "u64": 4}

CPRE = """typedef unsigned char uint8_t; typedef unsigned short uint16_t; typedef unsigned int uint32_t;
typedef unsigned long long uint64_t; typedef signed char int8_t; typedef short int16_t; typedef int int32_t;
typedef long long int64_t; typedef unsigned long size_t; typedef long ssize_t; typedef struct _F FILE;
typedef unsigned int uInt; typedef unsigned long uLong; typedef int bool; typedef long intptr_t;
typedef unsigned long uintptr_t; typedef char *va_list;
"""


def promote(t):
    return "i32" if RANK[t] < 3 else t


def arith(a, b):
    a, b = promote(a), promote(b)
    if RANK[a] != RANK[b]:
        return a if RANK[a] > RANK[b] else b
    return a if a[0] == "u" else b


class CF:
    """Translate one C function to the statement language."""

    def __init__(self, typedefs, arrays, inline):
        self.td, self.arrays, self.inline = typedefs, dict(arrays), inline
        self.vt = {}

    def ctype(self, node):
        from pycparser import c_ast
        while isinstance(node, c_ast.TypeDecl):
            node = node.type
        if isinstance(node, c_ast.IdentifierType):
            name = " ".join(x for x in node.names if x not in ("const", "volatile", "static"))
            name = self.td.get(name, name)
            name = name.replace("long int", "long").replace("short int", "short").replace("unsigned long long int", "unsigned long long")
            if name in CTYPES:
                return CTYPES[name][0]
        raise Unsupported("type")

    def decltype(self, d):
        from pycparser import c_ast
        t = d.type
        if isinstance(t, c_ast.ArrayDecl):
            return "arr", self.ctype(t.type)
        if isinstance(t, c_ast.PtrDecl):
            try:
                return "arr", self.ctype(t.type)
            except Unsupported:
                return "ptr", None
        return "scalar", self.ctype(t)

    def conv(self, term, frm, to):
        if to is None or frm == to:
            return term
        bits_from, bits_to = int(frm[1:]), int(to[1:])
        if frm[0] == "u" and bits_from < bits_to:
            return term   # an unsigned value always fits a wider type unchanged
        if to[0] == "u" and bits_to < 64:
            return mask(term, to)
        if to in ("i8", "i16", "i32") and not (frm[0] == "i" and bits_from <= bits_to):
            return mask(term, to)
        return term

    def read(self, name):
        t = self.vt.get(name)
        if t is None:
            raise Unsupported("unknown var " + name)
        return mask(name, t) if t not in ("i64", "u64") else name, t

    def e(self, n):
        from pycparser import c_ast
        if isinstance(n, c_ast.Constant):
            if n.type in ("int", "unsigned int", "long int", "unsigned long int", "long long int",
                          "unsigned long long int") or n.type.endswith("int"):
                v = n.value.lower().rstrip("ul")
                val = int(v, 16) if v.startswith("0x") else (int(v, 8) if v.startswith("0") and len(v) > 1 else int(v))
                suf = n.value.lower()[len(v):]
                t = "u64" if "l" in suf and "u" in suf else ("i64" if "l" in suf else ("u32" if "u" in suf else "i32"))
                if t == "i32" and val >= 1 << 31:
                    t = "u32" if val < 1 << 32 else "i64"
                if t == "u32" and val >= 1 << 32:
                    t = "u64"
                return str(val), t
            if n.type == "char":
                s = n.value[1:-1]
                if len(s) == 1:
                    return str(ord(s)), "i32"
            raise Unsupported("const")
        if isinstance(n, c_ast.ID):
            return self.read(n.name)
        if isinstance(n, c_ast.Cast):
            a, t = self.e(n.expr)
            to = self.ctype(n.to_type.type)
            return self.conv(a, t, to), to
        if isinstance(n, c_ast.ArrayRef) and isinstance(n.name, c_ast.ID) and n.name.name in self.arrays:
            i, _ = self.e(n.subscript)
            et = self.arrays[n.name.name]
            return mask(("idx", n.name.name, i), et) if et not in ("i64", "u64") else ("idx", n.name.name, i), et
        if isinstance(n, c_ast.TernaryOp):
            c, _ = self.e(n.cond)
            a, ta = self.e(n.iftrue)
            b, tb = self.e(n.iffalse)
            t = arith(ta, tb)
            return ("ite", ("ne", c, "0"), self.conv(a, ta, t), self.conv(b, tb, t)), t
        if isinstance(n, c_ast.UnaryOp):
            if n.op == "*" and isinstance(n.expr, c_ast.ID) and n.expr.name in self.arrays:
                et = self.arrays[n.expr.name]
                return mask(("idx", n.expr.name, "0"), et), et
            if n.op in ("-", "~", "!", "+"):
                a, t = self.e(n.expr)
                t = promote(t)
                if n.op == "+":
                    return a, t
                if n.op == "!":
                    return ("eq", a, "0"), "i32"
                r = ("neg", a) if n.op == "-" else ("~", a)
                return (mask(r, t) if t[0] == "u" and t != "u64" else r), t
            raise Unsupported("unary " + n.op)
        if isinstance(n, c_ast.BinaryOp):
            op = n.op
            a, ta = self.e(n.left)
            b, tb = self.e(n.right)
            if op in ("&&", "||"):
                ca, cb = ("ne", a, "0"), ("ne", b, "0")
                return (("ite", ca, cb, "0") if op == "&&" else ("ite", ca, "1", cb)), "i32"
            if op in ("<<", ">>"):
                t = promote(ta)
                if op == "<<":
                    r = ("<<", a, b)
                    return (mask(r, t) if t == "u32" else r), t
                if t == "u64":
                    if is_num(b) and 0 < int(b) < 64:
                        return ("&", (">>", a, b), str((1 << (64 - int(b))) - 1)), t
                    if is_num(b) and int(b) == 0:
                        return a, t
                    return ("call", "lshr64", a, b), t
                return (">>", a, b), t
            t = arith(ta, tb)
            # the usual arithmetic conversions: both operands to the common
            # type first (int -1 against 1U compares 0xffffffff with 1)
            a, b = self.conv(a, ta, t), self.conv(b, tb, t)
            if op in ("<", ">", "<=", ">=", "==", "!="):
                x, y = (a, b) if op in ("<", "<=", "==", "!=") else (b, a)
                o = {"<": "lt", ">": "lt", "<=": "le", ">=": "le", "==": "eq", "!=": "ne"}[op]
                if t == "u64" and o in ("lt", "le"):
                    return (("ult", x, y) if o == "lt" else ("-", "1", ("ult", y, x))), "i32"
                return (o, x, y), "i32"
            if op in ("/", "%"):
                if t[0] == "u" and t != "u64":
                    return (("//" if op == "/" else "%"), a, b), t
                return ("call", "cdiv" if op == "/" else "cmod", a, b), t
            ops = {"+": "+", "-": "-", "*": "*", "&": "&", "|": "|", "^": "^"}
            if op not in ops:
                raise Unsupported("binop " + op)
            r = (ops[op], a, b)
            return (mask(r, t) if t == "u32" else r), t
        if isinstance(n, c_ast.FuncCall) and isinstance(n.name, c_ast.ID):
            args = [self.e(x)[0] for x in (n.args.exprs if n.args else [])]
            f = self.inline.get(n.name.name)
            if f is not None:
                # the body is substituted when the unit runs (Ctx.inline);
                # here only the helper's return type is needed
                return ("call", n.name.name, *args), f[0]
            return ("call", n.name.name, *args), "i64"
        if isinstance(n, c_ast.StructRef) and isinstance(n.name, c_ast.ID) and isinstance(n.field, c_ast.ID):
            return n.name.name + "." + n.field.name, "i64"
        raise Unsupported(type(n).__name__)

    def assign_to(self, name, value, vt):
        t = self.vt.get(name)
        if t is None:
            raise Unsupported("assign to unknown")
        return ("assign", name, self.conv(value, vt, t))

    def s(self, n):
        from pycparser import c_ast
        out = []
        if n is None:
            return out
        if isinstance(n, c_ast.Compound):
            for x in n.block_items or []:
                out += self.s(x)
            return out
        try:
            if isinstance(n, c_ast.Decl):
                kind, t = self.decltype(n)
                if kind == "arr":
                    self.arrays[n.name] = t
                    if n.init is not None:
                        out.append(("store", n.name, "0", "0"))
                    return out
                if kind == "ptr":
                    return out
                self.vt[n.name] = t
                if n.init is not None:
                    v, vt = self.e(n.init)
                    out.append(self.assign_to(n.name, v, vt))
                return out
            if isinstance(n, c_ast.DeclList):
                for d in n.decls:
                    out += self.s(d)
                return out
            if isinstance(n, c_ast.Assignment):
                v, vt = self.e(n.rvalue)
                if n.op != "=":
                    left = n.lvalue
                    v, vt = self.e(c_ast.BinaryOp(n.op[:-1], left, n.rvalue))
                if isinstance(n.lvalue, c_ast.ID):
                    return [self.assign_to(n.lvalue.name, v, vt)]
                if isinstance(n.lvalue, c_ast.ArrayRef) and isinstance(n.lvalue.name, c_ast.ID):
                    a = n.lvalue.name.name
                    try:
                        ix = self.e(n.lvalue.subscript)[0]
                        et = self.arrays.get(a)
                        val = self.conv(v, vt, et) if et else v
                    except Unsupported:
                        ix, val = "0", v
                    return [("store", a, ix, val)]
                if isinstance(n.lvalue, c_ast.UnaryOp) and isinstance(n.lvalue.expr, c_ast.ID):
                    return [("store", n.lvalue.expr.name, "0", v)]
                return [("stop",)]
            if isinstance(n, c_ast.UnaryOp) and n.op in ("p++", "++", "p--", "--"):
                if isinstance(n.expr, c_ast.ID):
                    one = c_ast.Constant("int", "1")
                    v, vt = self.e(c_ast.BinaryOp("+" if "+" in n.op else "-", n.expr, one))
                    return [self.assign_to(n.expr.name, v, vt)]
                if isinstance(n.expr, c_ast.ArrayRef) and isinstance(n.expr.name, c_ast.ID):
                    return [("store", n.expr.name.name, "0", "0")]
                return [("stop",)]
            if isinstance(n, c_ast.If):
                c, _ = self.e(n.cond)
                return [("if", ("ne", c, "0"), self.s(n.iftrue), self.s(n.iffalse))]
            if isinstance(n, c_ast.For):
                pre = self.s(n.init) if n.init is not None else []
                if n.cond is None:
                    return pre + [("stop",)]
                c, _ = self.e(n.cond)
                body = self.s(n.stmt) + (self.s(n.next) if n.next is not None else [])
                if any(x == ("stop",) for x in flat(body)):
                    return pre + [("stop",)]
                return pre + [("loop", ("ne", c, "0"), body)]
            if isinstance(n, c_ast.While):
                c, _ = self.e(n.cond)
                body = self.s(n.stmt)
                if any(x == ("stop",) for x in flat(body)):
                    return [("stop",)]
                return [("loop", ("ne", c, "0"), body)]
            if isinstance(n, c_ast.Return):
                if n.expr is None:
                    return [("stop",)]
                v, vt = self.e(n.expr)
                return [("return", self.conv(v, vt, self.ret))]
            if isinstance(n, c_ast.FuncCall):
                args = []
                for x in (n.args.exprs if n.args else []):
                    if isinstance(x, c_ast.ID):
                        args.append(x.name)
                    elif isinstance(x, c_ast.UnaryOp) and isinstance(x.expr, c_ast.ID):
                        args.append(x.expr.name)
                return [("effect", getattr(n.name, "name", "?"), args)]
            if isinstance(n, c_ast.EmptyStatement):
                return []
        except Unsupported:
            return [("stop",)]
        return [("stop",)]


def flat(stmts):
    for s in stmts:
        yield s
        if s[0] == "if":
            yield from flat(s[2])
            yield from flat(s[3])
        elif s[0] == "loop":
            yield from flat(s[2])


def preprocess(path):
    src = open(path, encoding="utf-8", errors="replace").read()
    src = "\n".join(ln for ln in src.split("\n") if not ln.lstrip().startswith("#include"))
    p = subprocess.run(["gcc", "-E", "-P", "-x", "c", "-", "-D__attribute__(x)=", "-D__inline=inline",
                        "-D__restrict=", "-Drestrict=", "-D__extension__=",
                        "-Dva_start(a,b)=0", "-Dva_end(a)=0", "-Dva_arg(a,t)=(*(t*)0)", "-Dva_copy(a,b)=0",
                        '-DPRIu64="lu"', '-DPRId64="ld"', '-DPRIx64="lx"', '-DPRIu32="u"', '-DPRIx32="x"'],
                       input=CPRE + src, capture_output=True, text=True, timeout=60)
    if p.returncode != 0:
        raise Unsupported("cpp")
    return p.stdout


CKW = {"int", "long", "short", "char", "unsigned", "signed", "void", "const", "static", "struct", "union",
       "enum", "return", "if", "else", "for", "while", "do", "sizeof", "typedef", "extern", "volatile",
       "inline", "float", "double", "register", "auto", "switch", "case", "default", "break", "continue"}


def const_init(ext):
    """The integer entries of a constant array's initializer, or None."""
    from pycparser import c_ast
    init = getattr(ext, "init", None)
    if not isinstance(init, c_ast.InitList) or not init.exprs:
        return None
    out = []
    for e in init.exprs:
        neg = False
        if isinstance(e, c_ast.UnaryOp) and e.op == "-":
            neg, e = True, e.expr
        if not isinstance(e, c_ast.Constant) or e.type not in ("int", "unsigned int", "long", "unsigned long",
                                                                "long long", "unsigned long long"):
            return None
        try:
            v = int(e.value.rstrip("uUlL"), 0)
        except ValueError:
            return None
        out.append(-v if neg else v)
    return out


def parse_c(path):
    """Parse with the system headers left out. A type those headers would
    have named (z_off_t, XXH64_hash_t, ...) stops the parser just after
    it; each such name is declared as a 64-bit integer type (unsigned
    when its name says so) and the parse is tried again."""
    from pycparser import c_parser
    src = preprocess(path)
    extra = []
    for _ in range(12):
        try:
            return c_parser.CParser().parse("".join(extra) + src, filename=os.path.basename(path)), len(extra)
        except Exception as e:  # pycparser raises ParseError
            m = re.search(r":(\d+):(\d+): ", str(e))
            if not m:
                # no position: name every unknown type a parameter list uses
                known = set(re.findall(r"typedef[^;]*?([A-Za-z_]\w*)\s*;", CPRE + src)) | CKW
                pat = r"[(,]\s*(?:const\s+)?([A-Za-z_]\w*)\s*(?:\*+\s*[A-Za-z_]\w*|\*+|\s+[A-Za-z_]\w*)\s*(?=[,)\[])"
                new = sorted(set(re.findall(pat, src)) - known - {x.split()[-1].rstrip(";") for x in extra})
                if not new:
                    raise
                extra += [f"typedef long {n};\n" for n in new]
                continue
            ln = int(m.group(1)) - len(extra)
            lines = src.split("\n")
            if not 1 <= ln <= len(lines):
                raise
            line, col = lines[ln - 1], int(m.group(2)) - 1
            before = re.findall(r"[A-Za-z_]\w*", line[:col])
            at = re.match(r"[A-Za-z_]\w*", line[col:])
            cands = ([before[-1]] if "before: " in str(e) and before else []) + ([at.group(0)] if at else [])
            cands = [c for c in cands if c not in CKW and not any(f" {c};" in x for x in extra)]
            if not cands:
                raise
            name = cands[0]
            low = name.lower()
            base = "unsigned long" if low.startswith("u") or "uint" in low or "size" in low or "hash" in low else "long"
            extra.append(f"typedef {base} {name};\n")
    raise Unsupported("parse")


def collect_c(roots, out):
    from pycparser import c_parser, c_ast
    files = parsed = 0
    for root in roots:
        for d, ds, fs in os.walk(root):
            ds[:] = sorted(x for x in ds if not x.startswith(".") and x not in ("target", "node_modules"))
            for fn in sorted(fs):
                if not fn.endswith(".c"):
                    continue
                files += 1
                path = os.path.join(d, fn)
                rel = os.path.relpath(path, os.path.dirname(root))
                try:
                    ast_, _ = parse_c(path)
                except Exception:
                    continue
                parsed += 1
                td, arrays, funcs, ctables = {}, {}, [], {}
                for ext in ast_.ext:
                    if isinstance(ext, c_ast.Typedef):
                        t = ext.type
                        while isinstance(t, c_ast.TypeDecl):
                            t = t.type
                        if isinstance(t, c_ast.IdentifierType):
                            td[ext.name] = " ".join(t.names)
                    elif isinstance(ext, c_ast.Decl) and isinstance(ext.type, c_ast.ArrayDecl):
                        try:
                            arrays[ext.name] = CF(td, {}, {}).ctype(ext.type.type)
                        except Unsupported:
                            pass
                        vals = const_init(ext)
                        if vals and "const" in (ext.quals or []):
                            ctables[ext.name] = vals
                    elif isinstance(ext, c_ast.FuncDef):
                        funcs.append(ext)
                inline = {}
                bodies = []
                for f in funcs:
                    cf = CF(td, arrays, inline)
                    params = []
                    try:
                        cf.ret = cf.ctype(f.decl.type.type)
                    except Unsupported:
                        cf.ret = None
                    ok = True
                    for p in (f.decl.type.args.params if f.decl.type.args else []):
                        if not isinstance(p, c_ast.Decl):
                            continue
                        try:
                            kind, t = cf.decltype(p)
                        except Unsupported:
                            ok = False
                            break
                        if kind == "arr":
                            cf.arrays[p.name] = t
                        elif kind == "scalar":
                            cf.vt[p.name] = t
                        params.append(p.name)
                    if not ok:
                        continue
                    st = cf.s(f.body)
                    bodies.append((f.decl.name, params, st, cf))
                    if cf.ret is not None and pure_body(st):
                        inline[f.decl.name] = (cf.ret, make_inliner(params, st, {}))
                # inline pure helpers: the C front end emits calls; resolve now
                inl = {k: v[1] for k, v in inline.items()}
                start = len(out)
                for name, params, st, cf in bodies:
                    types = {p: cf.vt[p] for p in params if p in cf.vt}
                    n0 = len(out)
                    emit_fn("c", f"{rel}:{name}", params, st, inl, out, types)
                    for u in out[n0:]:  # only the units this function just emitted
                        if not u.types:
                            u.types = dict(cf.vt)
                            u.arrays = dict(cf.arrays)
                qualify(out[start:], {name: f"{name}@{defhash((params, st)):08x}"
                                      for name, params, st, cf in bodies if name not in inline})
                for u in out[start:]:
                    u.ctables = ctables
    return files, parsed


# ------------------------------------------------------------------ Python


_PYCOUNTERS = __import__("itertools").count()


def pyir(stmts):
    from pyfront import expr, No
    out = []
    for s in stmts:
        try:
            if isinstance(s, ast.Assign) and len(s.targets) == 1:
                tg = s.targets[0]
                if isinstance(tg, ast.Name):
                    out.append(("assign", tg.id, expr(s.value, {})))
                elif isinstance(tg, ast.Subscript) and isinstance(tg.value, ast.Name):
                    out.append(("store", tg.value.id, "0", "0"))
                else:
                    out.append(("stop",))
            elif isinstance(s, ast.AugAssign) and isinstance(s.target, ast.Name):
                out.append(("assign", s.target.id, expr(ast.BinOp(left=ast.Name(id=s.target.id), op=s.op, right=s.value), {})))
            elif isinstance(s, ast.AugAssign) and isinstance(s.target, ast.Subscript) and isinstance(s.target.value, ast.Name):
                out.append(("store", s.target.value.id, "0", "0"))
            elif isinstance(s, ast.If):
                out.append(("if", ("pycmp!=", expr(s.test, {}), "0"), pyir(s.body), pyir(s.orelse)))
            elif isinstance(s, ast.While) and not s.orelse:
                out.append(("loop", ("pycmp!=", expr(s.test, {}), "0"), pyir(s.body)))
            elif (isinstance(s, ast.For) and isinstance(s.target, ast.Name) and isinstance(s.iter, ast.Call)
                  and isinstance(s.iter.func, ast.Name) and s.iter.func.id == "range" and not s.orelse
                  and 1 <= len(s.iter.args) <= 3 and not s.iter.keywords):
                a = [expr(x, {}) for x in s.iter.args]
                lo, hi, step = ("0", a[0], "1") if len(a) == 1 else (a[0], a[1], a[2] if len(a) == 3 else "1")
                if not (is_num(step) and int(step) > 0):
                    out.append(("stop",))
                    continue
                v = s.target.id
                body = pyir(s.body)
                # range() is read once and Python rebinds v each iteration:
                # the while form is the same only if the body assigns
                # neither v nor anything the bound reads
                if v in assigned(body, []) or names(hi, set()) & set(assigned(body, [])):
                    out.append(("stop",))
                    continue
                out.append(("assign", v, lo))
                out.append(("loop", ("pycmp<", v, hi), body + [("assign", v, ("+", v, step))]))
            elif (isinstance(s, ast.For) and isinstance(s.target, ast.Name) and isinstance(s.iter, ast.Name)
                  and not s.orelse):
                # for x in seq  ==  i = 0; while i < len(seq): x = seq[i]; ...; i += 1
                # with i a fresh name for each loop (# is in no Python name),
                # so nested loops over one sequence keep separate counters
                k, seq = f"#i{next(_PYCOUNTERS)}_{s.iter.id}", s.iter.id
                body = pyir(s.body)
                # the iterator holds the sequence it started with: a body
                # that rebinds or changes it is not this while loop
                if seq in assigned(body, []) or seq in stores(body, set()):
                    out.append(("stop",))
                    continue
                out.append(("assign", k, "0"))
                out.append(("loop", ("pycmp<", k, ("pycall", "len", seq)),
                            [("assign", s.target.id, ("pyidx", seq, k))] + body
                            + [("assign", k, ("+", k, "1"))]))
            elif isinstance(s, ast.Return) and s.value is not None:
                out.append(("return", expr(s.value, {})))
            elif isinstance(s, ast.Expr) and isinstance(s.value, ast.Call):
                c = s.value
                name = c.func.id if isinstance(c.func, ast.Name) else (
                    c.func.attr if isinstance(c.func, ast.Attribute) else "?")
                args = [x.id for x in c.args if isinstance(x, ast.Name)]
                if isinstance(c.func, ast.Attribute) and isinstance(c.func.value, ast.Name):
                    args.append(c.func.value.id)
                out.append(("effect", name, args))
            elif isinstance(s, (ast.Pass, ast.Expr)):
                continue
            else:
                out.append(("stop",))
        except No:
            out.append(("stop",))
    return out


def py_wrap_units(units, start):
    """Python units compute over the integers: wrap every component."""
    for u in units[start:]:
        u.comps = {k: ("py", t) for k, t in u.comps.items()}
        if u.guard is not None:
            u.guard = ("py", u.guard)


def collect_python(roots, out, skip=(".git", "node_modules", "target", "__pycache__")):
    files = 0
    for root in roots:
        for d, ds, fs in os.walk(root):
            ds[:] = sorted(x for x in ds if x not in skip)
            for fn in sorted(fs):
                if not fn.endswith(".py"):
                    continue
                p = os.path.join(d, fn)
                try:
                    tree = ast.parse(open(p, encoding="utf-8", errors="replace").read())
                except SyntaxError:
                    continue
                files += 1
                rel = os.path.relpath(p, os.path.dirname(root))
                fdefs = [f for f in tree.body if isinstance(f, ast.FunctionDef)]
                inline = {}
                for f in fdefs:
                    st = pyir(f.body)
                    if pure_body(st) and not f.args.vararg and not f.args.kwarg:
                        inline[f.name] = make_inliner([a.arg for a in f.args.args], st, inline, "py")
                first = len(out)
                for f in ast.walk(tree):
                    if not isinstance(f, ast.FunctionDef):
                        continue
                    start = len(out)
                    emit_fn("py", f"{rel}:{f.name}", [a.arg for a in f.args.args], pyir(f.body),
                            inline, out, {})
                    py_wrap_units(out, start)
                qualify(out[first:], {f.name: f"{f.name}@{defhash(ast.dump(f)):08x}"
                                      for f in fdefs if f.name not in inline})
    return files


# ------------------------------------------------------------- all units


def readvars(u):
    """Replace every array read by a read input; keep its text."""
    memo = {}

    def go(t):
        if isinstance(t, str):
            return t
        h, *k = t
        if h in ("idx", "pyidx"):
            i = go(k[1])
            text = f"{k[0]}[{sexpr(i)}]"
            v = memo.get(text)
            if v is None:
                v = f"r:{k[0]}:{zlib.crc32(text.encode()) & 0xFFFFFF:06x}"
                memo[text] = v
                u.reads[v] = text
                arr_t = getattr(u, "arrays", {}).get(k[0])
                if arr_t:
                    u.types[v] = arr_t
            return v
        if h in ("call", "pycall"):
            return (h, k[0], *[go(x) for x in k[1:]])
        return (h, *[go(x) for x in k])

    u.comps = {k: go(t) for k, t in u.comps.items()}
    if u.guard is not None:
        u.guard = go(u.guard)


def collect_all(idol_root, c_roots, py_roots):
    out = []
    stats = {"idol_files": collect_idol(idol_root, out) if idol_root else 0}
    stats["c_files"], stats["c_parsed"] = collect_c(c_roots, out) if c_roots else (0, 0)
    stats["py_files"] = collect_python(py_roots, out) if py_roots else 0
    from tables import apply_tables
    stats["tables"] = []
    apply_tables(out, idol_root, stats["tables"])
    for u in out:
        readvars(u)
        # a loop may copy one variable into another (b = a); a function's
        # bare variable or constant result says nothing worth matching
        u.comps = {k: t for k, t in u.comps.items()
                   if dsize(t, set()) <= 400 and tsize(t, {}) <= TREE
                   and (u.kind == "loop" or not isinstance(t, str))}
    out = [u for u in out if u.comps]
    for lang in ("idol", "c", "py"):
        stats[f"{lang}_fn_units"] = sum(1 for u in out if u.lang == lang and u.kind == "fn")
        stats[f"{lang}_loop_units"] = sum(1 for u in out if u.lang == lang and u.kind == "loop")
    return out, stats


def source_tree_fingerprint(root):
    """Hash relative source paths and bytes so same-size edits cannot reuse a cache."""
    h = hashlib.sha256()
    for dp, dn, fn in os.walk(root):
        dn[:] = sorted(x for x in dn if not x.startswith("."))
        for name in sorted(fn):
            if not name.endswith((".id", ".c", ".h", ".py")):
                continue
            path = os.path.join(dp, name)
            rel = os.path.relpath(path, root).replace(os.sep, "/").encode()
            content = hashlib.sha256()
            with open(path, "rb") as f:
                for block in iter(lambda: f.read(1024 * 1024), b""):
                    content.update(block)
            h.update(len(rel).to_bytes(8, "big"))
            h.update(rel)
            h.update(content.digest())
    return h.digest()


def collect_cached(idol_root, c_roots, py_roots):
    """collect_all, cached by root paths, source contents and this directory's code.
    Set UNITS_CACHE to a directory to use it; unset, it is collect_all."""
    d = os.environ.get("UNITS_CACHE")
    if not d:
        return collect_all(idol_root, c_roots, py_roots)
    import hashlib
    import pickle
    h = hashlib.sha256()
    here = os.path.dirname(os.path.abspath(__file__))
    for f in sorted(os.listdir(here)):
        if f.endswith(".py"):
            h.update(f.encode() + open(os.path.join(here, f), "rb").read())
    for r in [idol_root or ""] + list(c_roots) + ["--"] + list(py_roots):
        h.update(r.encode() + b"\0")
        if r:
            h.update(source_tree_fingerprint(r))
    p = os.path.join(d, h.hexdigest()[:16] + ".pkl")
    # a pickle runs code when loaded: only read one from a directory and
    # file this user owns and nobody else can write
    def trusted(x):
        st = os.stat(x)
        return st.st_uid == os.getuid() and not st.st_mode & 0o022
    if os.path.exists(p) and trusted(d) and trusted(p):
        try:
            with open(p, "rb") as f:
                return pickle.load(f)
        except Exception:  # a torn or stale entry is a miss
            pass
    res = collect_all(idol_root, c_roots, py_roots)
    os.makedirs(d, mode=0o700, exist_ok=True)
    import tempfile
    fd, tmp = tempfile.mkstemp(dir=d, suffix=".tmp")   # one temporary file per writer
    try:
        with os.fdopen(fd, "wb") as f:
            pickle.dump(res, f)
        os.replace(tmp, p)
    except (pickle.PicklingError, TypeError, AttributeError, RecursionError, OSError):
        if os.path.exists(tmp):
            os.remove(tmp)
    return res
