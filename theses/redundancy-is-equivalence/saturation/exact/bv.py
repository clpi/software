"""Finest-grain semantics for the obligation language, in Z3.

Every variable ranges over all 2^64 two's-complement values, and every
index read idx_s(e) and call f(args) is an uninterpreted function: an
equality holds only if it holds for every input and every callee.
Operators match wsat's eval exactly (wrapping arithmetic, shift amount
taken mod 64, arithmetic right shift, floored division and remainder as Idol's
// and % (docs/rulings.md; the remainder takes the divisor's sign),
with x/0 = x%0 = 0), so a point where eval disagrees is a valid
counterexample here too.
"""

import z3

W = 64


def parse(s):
    toks = s.replace("(", " ( ").replace(")", " ) ").split()
    pos = 0

    def go():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t != "(":
            return t
        head = toks[pos]
        pos += 1
        kids = []
        while toks[pos] != ")":
            kids.append(go())
        pos += 1
        return (head, *kids)

    return go()


class Sem:
    def __init__(self):
        self.vars, self.funs = {}, {}
        self.approx = False  # a stand-in function was used for a Python operator

    def var(self, name):
        if name not in self.vars:
            self.vars[name] = z3.BitVec(name, W)
        return self.vars[name]

    def fun(self, name, arity):
        k = (name, arity)
        if k not in self.funs:
            self.funs[k] = z3.Function(f"{name}/{arity}", *([z3.BitVecSort(W)] * (arity + 1)))
        return self.funs[k]

    def ifun(self, name, arity):
        k = ("i:" + name, arity)
        if k not in self.funs:
            self.funs[k] = z3.Function(f"{name}/{arity}i", *([z3.IntSort()] * (arity + 1)))
        return self.funs[k]

    def zterm(self, t):
        """A Python expression over the integers; inputs are 64-bit values."""
        if isinstance(t, str):
            if t.lstrip("-").isdigit():
                return z3.IntVal(int(t))
            return z3.BV2Int(self.var(t), is_signed=True)
        h, *k = t
        if h in ("pycall", "pyidx"):
            args = [self.zterm(x) for x in k[1:]]
            if not args:
                return z3.Int(h + "_" + k[0])
            return self.ifun(h + "_" + k[0], len(args))(*args)
        a = [self.zterm(x) for x in k] if h != "py<<" else [self.zterm(k[0])]
        if h == "+":
            return a[0] + a[1]
        if h == "-":
            return a[0] - a[1]
        if h == "*":
            return a[0] * a[1]
        if h == "neg":
            return -a[0]
        if h == "~":
            return -a[0] - 1
        if h == "py<<":
            return a[0] * (2 ** int(k[1]))
        if h == "py>>" and isinstance(k[1], str) and k[1].isdigit():
            return a[0] / (2 ** int(k[1]))  # floored, as Idol, by a positive divisor
        if h in ("py//", "py%"):
            x, y = a
            q = z3.If(y > 0, x / y, (-x) / (-y))  # Python floor division
            r = q if h == "py//" else x - y * q
            return z3.If(y == 0, self.ifun("div0_" + h, 1)(x), r)
        if h.startswith("pycmp"):
            op = h[5:]
            c = {"<": a[0] < a[1], "<=": a[0] <= a[1], ">": a[0] > a[1], ">=": a[0] >= a[1],
                 "==": a[0] == a[1], "!=": a[0] != a[1]}[op]
            return z3.If(c, z3.IntVal(1), z3.IntVal(0))
        if h == "pyite":
            return z3.If(a[0] != 0, a[1], a[2])
        # bitwise over the integers and shifts by a variable amount have no
        # exact integer encoding here: a stand-in function, which can only
        # prove equalities; a counterexample is checked concretely
        self.approx = True
        return self.ifun("z" + h, len(a))(*a)

    def term(self, t):
        if not isinstance(t, str) and t[0] == "py":
            b = py2idol(t[1])
            if b is not None:
                return self.term(b)
            return z3.Int2BV(self.zterm(t[1]), W)
        if isinstance(t, str):
            if t.lstrip("-").isdigit():
                return z3.BitVecVal(int(t) & ((1 << W) - 1), W)
            return self.var(t)
        h, *k = t
        if h == "idx":
            return self.fun("idx_" + k[0], 1)(self.term(k[1]))
        if h == "call":
            args = [self.term(x) for x in k[1:]]
            if not args:
                return self.fun("call_" + k[0], 0)() if False else z3.BitVec("call_" + k[0], W)
            return self.fun("call_" + k[0], len(args))(*args)
        a = [self.term(x) for x in k]
        if h == "+":
            return a[0] + a[1]
        if h == "*":
            return a[0] * a[1]
        if h == "-":
            return a[0] - a[1]
        if h == "neg":
            return -a[0]
        if h == "<<":
            return a[0] << (a[1] & 63)
        if h == ">>":
            return a[0] >> (a[1] & 63)  # arithmetic, as i64::wrapping_shr
        if h in ("//", "%"):
            x, y = a
            r0 = z3.SRem(x, y)  # the dividend's sign; floor moves it to the divisor's
            fix = z3.And(r0 != 0, (r0 < 0) != (y < 0))
            if h == "%":
                return z3.If(y == 0, z3.BitVecVal(0, W), z3.If(fix, r0 + y, r0))
            q0 = x / y  # truncating; INT64_MIN / -1 wraps, as Idol
            return z3.If(y == 0, z3.BitVecVal(0, W), z3.If(fix, q0 - 1, q0))
        if h == "&":
            return a[0] & a[1]
        if h == "|":
            return a[0] | a[1]
        if h == "^":
            return a[0] ^ a[1]
        if h == "~":
            return ~a[0]
        one, zero = z3.BitVecVal(1, W), z3.BitVecVal(0, W)
        if h == "lt":
            return z3.If(a[0] < a[1], one, zero)
        if h == "le":
            return z3.If(a[0] <= a[1], one, zero)
        if h == "eq":
            return z3.If(a[0] == a[1], one, zero)
        if h == "ne":
            return z3.If(a[0] != a[1], one, zero)
        if h == "ult":
            return z3.If(z3.ULT(a[0], a[1]), one, zero)
        if h == "ite":
            return z3.If(a[0] != zero, a[1], a[2])
        raise ValueError(h)


def decide(a, b, timeout_ms=10000):
    """Return ('equal'|'differ'|'unknown', counterexample env or None)."""
    sem = Sem()
    ta, tb = sem.term(parse(a)), sem.term(parse(b))
    s = z3.Solver()
    s.set("timeout", timeout_ms)
    s.add(ta != tb)
    r = s.check()
    if r == z3.unsat:
        return "equal", None
    if r == z3.sat:
        m = s.model()
        env = {n: m.eval(v, model_completion=True).as_signed_long() for n, v in sem.vars.items()}
        if sem.approx:
            from sem import ev, Missing
            try:
                if ev(parse(a), env, [0]) == ev(parse(b), env, [0]):
                    return "unknown", None
            except Missing:
                return "unknown", None
        return "differ", env
    return "unknown", None


PYSAME = {"+": "+", "-": "-", "*": "*", "neg": "neg", "&": "&", "|": "|", "^": "^"}


def py2idol(t):
    """The Idol term with the same 64-bit value as Python term t, or None.
    Ring and bitwise operators commute with taking the low 64 bits, so they
    map to their Idol twins at any size; floor division, remainder and
    right shift by a constant map only when their argument's integer value
    stays within 64 bits. Lets the solver reason in bit-vectors alone
    instead of mixing integers and bit-vectors."""
    from nf import inrange, isconst, zrange, I64

    def go(u):
        if isinstance(u, str):
            return u
        h, *k = u
        if h in PYSAME:
            a = [go(x) for x in k]
            return None if None in a else (PYSAME[h], *a)
        if h == "~":
            a = go(k[0])
            return None if a is None else ("-", ("neg", a), "1")
        if h in ("py%", "py//") and isconst(k[1]) and int(k[1]) > 0 and inrange(k[0]):
            a = go(k[0])
            return None if a is None else (h[2:], a, k[1])
        if h == "py>>" and isconst(k[1]) and 0 <= int(k[1]) < 64 and inrange(k[0]):
            a = go(k[0])
            return None if a is None else (">>", a, k[1])
        if h.startswith("pycmp") and inrange(k[0]) and inrange(k[1]):
            # both sides' integer values are their 64-bit values, so the
            # comparison reads the same either way
            a = [go(x) for x in k]
            if None in a:
                return None
            op = h[5:]
            return {"<": ("lt", a[0], a[1]), "<=": ("le", a[0], a[1]), ">": ("lt", a[1], a[0]),
                    ">=": ("le", a[1], a[0]), "==": ("eq", a[0], a[1]), "!=": ("ne", a[0], a[1])}[op]
        if h == "pyite":
            # the branch taken depends on whether the condition is zero; its
            # Idol twin equals the condition's integer value modulo 2^64, so
            # the two agree on zero only if that value stays within 64 bits
            r = zrange(k[0])
            if r is None or r[0] < I64[0] or r[1] > I64[1]:
                return None
            a = [go(x) for x in k]
            return None if None in a else ("ite", *a)
        return None
    return go(t)
