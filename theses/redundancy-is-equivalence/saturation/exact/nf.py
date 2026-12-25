"""Exact normal form for the obligation language over Z/2^64.

Every term becomes a polynomial in atoms, then is reduced to the
canonical form of polynomial functions modulo 2^64: the falling
factorial basis, where the coefficient of x1^(j1)...xm^(jm) is reduced
modulo 2^64 / gcd(2^64, j1!...jm!). Two polynomials define the same
function on Z/2^64 exactly when their canonical forms are equal
(Singmaster 1974; the multivariate form is the product of the
univariate bases).

Atoms are the variables and every subterm the polynomial part cannot
see into: index reads, calls, division, remainder, right shift, shift
by a non-constant, and bitwise and. An atom is keyed by its operator
and the normal forms of its arguments, so atoms with equal arguments
are one atom (exact congruence for uninterpreted functions). Or and xor
are rewritten exactly into and: x|y = x+y-(x&y), x^y = x+y-2(x&y).

Equal keys mean equal functions for every input and every callee
(atoms are treated as free, which can only lose equalities, never add
them). Unequal keys prove nothing; the solver decides those.
"""

from functools import lru_cache
from math import factorial

N = 64
MOD = 1 << N
LIMIT = 4000  # monomials; beyond this the term gets no key


class TooBig(Exception):
    pass


def v2(n):
    return (n & -n).bit_length() - 1 if n else N


@lru_cache(maxsize=None)
def stirling2(e, j):
    if e == j:
        return 1
    if j == 0 or j > e:
        return 0
    return j * stirling2(e - 1, j) + stirling2(e - 1, j - 1)


def padd(a, b, k=1):
    out = dict(a)
    for m, c in b.items():
        out[m] = (out.get(m, 0) + k * c) % MOD
        if out[m] == 0:
            del out[m]
    return out


def mono_mul(m1, m2):
    d = dict(m1)
    for x, e in m2:
        d[x] = d.get(x, 0) + e
    return tuple(sorted(d.items()))


def pmul(a, b):
    out = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = mono_mul(m1, m2)
            out[m] = (out.get(m, 0) + c1 * c2) % MOD
            if out[m] == 0:
                del out[m]
        if len(out) > LIMIT:
            raise TooBig
    return out


def const(c):
    c %= MOD
    return {(): c} if c else {}


def atom(key):
    if len(key) > KEYMAX:
        raise TooBig  # a key past KEYMAX makes no key (as key_of), checked as it is built
    return {((key, 1),): 1}


def canonical(p, n=N):
    """Falling-factorial canonical form modulo 2^n, as a sorted tuple."""
    out = {}
    for m, c in p.items():
        terms = [((), c)]
        for x, e in m:
            nxt = []
            for fm, fc in terms:
                for j in range(1, e + 1):
                    s = stirling2(e, j)
                    if s:
                        nxt.append((fm + ((x, j),), fc * s))
            terms = nxt
            if len(terms) > LIMIT:
                raise TooBig
        for fm, fc in terms:
            out[fm] = out.get(fm, 0) + fc
    res = []
    for fm, fc in out.items():
        k = sum(v2(factorial(j)) for _, j in fm)
        if k >= n:
            continue
        r = fc % (1 << (n - k))
        if r:
            res.append((tuple(sorted(fm)), r))
    return tuple(sorted(res))


KEYMAX = 200_000   # longest atom key; a longer one means the form explodes


def key_of(p):
    k = repr(canonical(p))
    if len(k) > KEYMAX:
        raise TooBig
    return k


# Low bits and right shifts by constants, exactly:
#   x % 2^k  = x & (2^k - 1) = low_k(x), the residue of x mod 2^k
#   x // 2^k = x >> k         = shr_k(x)   (floored, positive divisor)
# low_k(x) depends only on x mod 2^k, so its key is x's canonical form
# modulo 2^k, where any low_j(q) with j >= k counts as q (it is
# congruent to q mod 2^k). shr_k(x) ignores x's low k bits, so its key
# is x - low_k(x).
INNER = {}


def expand_low(p, k):
    """p with every low_j atom, j >= k, replaced by what it was taken of,
    all the way down: modulo 2^k, low_j(q) and q are the same."""
    out = {}
    for m, c in p.items():
        term = const(c)
        for x, e in m:
            if x.startswith("low:") and int(x[4:x.index("(")]) >= k:
                f = expand_low(INNER[x], k)
            else:
                f = atom(x)
            for _ in range(e):
                term = pmul(term, f)
        out = padd(out, term)
    return out


def reduce_mod(p, k):
    return canonical(expand_low(p, k), k)


def low(p, k):
    if k >= N:
        return p
    r = reduce_mod(p, k)
    if not r:
        return {}
    if len(r) == 1 and r[0][1] == 1 and len(r[0][0]) == 1 and r[0][0][0][1] == 1:
        x = r[0][0][0][0]
        if x.startswith("low:") and int(x[4:x.index("(")]) <= k:
            return atom(x)
    if len(r) == 1 and r[0][0] == ():
        return const(r[0][1])
    key = f"low:{k}(" + repr(r) + ")"
    INNER.setdefault(key, p)
    return atom(key)


def shr(p, k):
    if k == 0:
        return p
    cleared = padd(p, low(p, k), -1)
    return atom(f"shr:{k}(" + key_of(cleared) + ")")


def uwidth(t):
    """A w with the term's 64-bit value always in [0, 2^w), or N."""
    if isinstance(t, str):
        if isconst(t) and int(t) >= 0:
            return min(int(t).bit_length(), N)
        return N
    h, *k = t
    if h == "&":
        return min(uwidth(k[0]), uwidth(k[1]))
    if h in ("|", "^"):
        return max(uwidth(k[0]), uwidth(k[1]))
    if h == ">>" and isconst(k[1]):
        w = uwidth(k[0])
        return max(w - (int(k[1]) & 63), 0) if w < N else N
    if h == "%" and isconst(k[1]) and int(k[1]) > 0:
        return (int(k[1]) - 1).bit_length()
    if h == "//" and isconst(k[1]) and int(k[1]) > 0:
        return uwidth(k[0])
    if h in ("lt", "le", "eq", "ne", "ult"):
        return 1
    if h == "ite":
        return max(uwidth(k[1]), uwidth(k[2]))
    return N


def pow2(t):
    """k when t is the constant 2^k with 0 <= k < 63, else None. k = 0
    (t = 1) gives x % 1 = 0 and x // 1 = x through low and shr."""
    if isinstance(t, str) and t.isdigit():
        v = int(t)
        if v >= 1 and v & (v - 1) == 0 and v.bit_length() - 1 < 63:
            return v.bit_length() - 1
    return None


def isconst(t):
    return isinstance(t, str) and t.lstrip("-").isdigit()


def poly(t, memo):
    if isinstance(t, str):
        if t.lstrip("-").isdigit():
            return const(int(t))
        return atom("v:" + t)
    s = repr(t)
    if s in memo:
        return memo[s]
    h, *k = t
    if h == "+":
        r = padd(poly(k[0], memo), poly(k[1], memo))
    elif h == "-":
        r = padd(poly(k[0], memo), poly(k[1], memo), -1)
    elif h == "neg":
        r = padd({}, poly(k[0], memo), -1)
    elif h == "*":
        r = pmul(poly(k[0], memo), poly(k[1], memo))
    elif h == "<<" and isinstance(k[1], str) and k[1].lstrip("-").isdigit():
        r = pmul(poly(k[0], memo), const(1 << (int(k[1]) & 63)))
    elif h == "py":
        r = poly(k[0], memo)
    elif h == "~":
        r = padd(padd({}, poly(k[0], memo), -1), const(-1))
    elif h == "py<<":
        if int(k[1]) < 0:
            raise TooBig  # Python raises on a negative count: no value to normalize
        r = pmul(poly(k[0], memo), const(1 << int(k[1])))
    elif h in ("py%", "py//", "py>>") and isconst(k[1]) and int(k[1]) > 0 and inrange(k[0]) \
            and (h != "py>>" or int(k[1]) < 64):
        # the dividend's integer value is its 64-bit value, and floor and
        # Idol's floored division agree for a positive divisor: the Python
        # operator is the 64-bit one on the same argument. A right shift
        # maps only below 64: Idol's >> takes the amount mod 64, Python's
        # x >> 64 is the sign (found by clear/nf_fuzz.py: (| x x) and
        # (py>> x 64) got one form)
        r = poly((h[2:], k[0], k[1]), memo)
    elif h in PYATOM:
        r = pyatom(h, k, memo)
        if r is None:
            r = poly(k[1], memo)
    elif h in ("|", "^"):
        a, b = poly(k[0], memo), poly(k[1], memo)
        conj = poly(("&", k[0], k[1]), memo)
        r = padd(padd(a, b), conj, -1 if h == "|" else -2)
    elif h == "%" and pow2(k[1]) is not None:
        r = low(poly(k[0], memo), pow2(k[1]))
    elif h == "%" and isconst(k[1]) and int(k[1]) > 0 and inrange(k[0]):
        # x % m depends only on x's integer value mod m, and an in-range
        # x's integer value is its 64-bit value: key on the integer
        # polynomial with coefficients reduced mod m
        m = int(k[1])
        ip = {mm: c % m for mm, c in ipoly(k[0], memo).items() if c % m}
        r = atom(f"mod:{m}(" + repr(sorted(ip.items())) + ")")
    elif h == "//" and pow2(k[1]) is not None:
        r = shr(poly(k[0], memo), pow2(k[1]))
    elif h == ">>" and isconst(k[1]):
        r = shr(poly(k[0], memo), int(k[1]) & 63)
    elif h == "&" and isconst(k[1]) and pow2(str((int(k[1]) & (MOD - 1)) + 1)) is not None:
        # the mask is the constant's 64-bit value (a literal past 64 bits
        # used to reach pow2 unreduced and crash on None)
        r = low(poly(k[0], memo), pow2(str((int(k[1]) & (MOD - 1)) + 1)))
    elif h == "&" and isconst(k[0]) and pow2(str((int(k[0]) & (MOD - 1)) + 1)) is not None:
        r = low(poly(k[1], memo), pow2(str((int(k[0]) & (MOD - 1)) + 1)))
    elif h == "&":
        a, b = poly(k[0], memo), poly(k[1], memo)
        w = min(uwidth(k[0]), uwidth(k[1]))
        if w < N:
            # one side is below 2^w, so no bit at or above w survives and
            # each side counts only modulo 2^w
            a, b = low(a, w), low(b, w)
        ka, kb = key_of(a), key_of(b)
        if ka == kb:
            r = a
        elif not a or not b:
            r = {}
        elif a == const(-1):
            r = b
        elif b == const(-1):
            r = a
        else:
            r = atom("&(" + ",".join(sorted((ka, kb))) + ")")
    elif h in ("idx", "call"):
        args = [key_of(poly(x, memo)) for x in k[1:]]
        r = atom(f"{h}:{k[0]}(" + ",".join(args) + ")")
    else:
        args = [key_of(poly(x, memo)) for x in k]
        r = atom(f"{h}(" + ",".join(args) + ")")
    memo[s] = r
    return r


# Python terms, wrapped as (py t): the 64-bit observer applied to a
# Python expression. Inputs are 64-bit values, the Python expression is
# computed over the integers, and the result is read modulo 2^64. Ring
# and bitwise operators commute with reading modulo 2^64, so they share
# the 64-bit ring above. Floor division, remainder, right shift,
# comparisons, conditionals, calls and index reads see the whole
# integer, so they are atoms keyed by their arguments' exact forms over
# the integers (zpoly): formal polynomials, equal as functions on Z
# exactly when equal as polynomials.
PYATOM = ("py//", "py%", "py>>", "py<<v", "pyite", "pycall", "pyidx") + tuple(
    "pycmp" + c for c in ("<", "<=", ">", ">=", "==", "!="))


I64 = (-(1 << 63), (1 << 63) - 1)


def zrange(t):
    """Interval of a Python subterm's integer value over all 64-bit
    inputs, or None when unbounded or unknown."""
    if isinstance(t, str):
        if t.lstrip("-").isdigit():
            v = int(t)
            return (v, v)
        return I64
    h, *k = t
    if h in ("+", "-", "*"):
        a, b = zrange(k[0]), zrange(k[1])
        if a is None or b is None:
            return None
        if h == "+":
            return (a[0] + b[0], a[1] + b[1])
        if h == "-":
            return (a[0] - b[1], a[1] - b[0])
        ps = [x * y for x in a for y in b]
        return (min(ps), max(ps))
    if h == "neg":
        a = zrange(k[0])
        return None if a is None else (-a[1], -a[0])
    if h == "~":
        a = zrange(k[0])
        return None if a is None else (-a[1] - 1, -a[0] - 1)
    if h in ("py%", "py//", "%", "//") and isconst(k[1]) and int(k[1]) > 0:
        m, a = int(k[1]), zrange(k[0])
        if h in ("py%", "%"):
            return (0, m - 1)
        return None if a is None else (a[0] // m, a[1] // m)
    if h in ("py>>", ">>") and isconst(k[1]) and 0 <= int(k[1]) < 64:
        a = zrange(k[0])
        return None if a is None else (a[0] >> int(k[1]), a[1] >> int(k[1]))
    if h == "&":
        for x, y in ((k[0], k[1]), (k[1], k[0])):
            if isconst(y) and int(y) >= 0:
                return (0, int(y))
        a, b = zrange(k[0]), zrange(k[1])
        if a and b and a[0] >= 0 and b[0] >= 0:
            return (0, min(a[1], b[1]))
        return None
    if h in ("|", "^"):
        a, b = zrange(k[0]), zrange(k[1])
        if a and b and a[0] >= 0 and b[0] >= 0:
            return (0, (1 << max(a[1], b[1]).bit_length()) - 1)
        return None
    if h.startswith("pycmp"):
        return (0, 1)
    if h == "pyite":
        a, b = zrange(k[1]), zrange(k[2])
        return None if a is None or b is None else (min(a[0], b[0]), max(a[1], b[1]))
    return None


def inrange(t):
    """Every subterm's integer value stays within 64 bits, so the term's
    integer value is its 64-bit value, in either language."""
    r = zrange(t)
    if r is None or r[0] < I64[0] or r[1] > I64[1]:
        return False
    if isinstance(t, str):
        return True
    h, *k = t
    if h in ("idx", "call", "pycall", "pyidx"):
        return True
    return all(inrange(x) for x in k)


def ipoly(t, memo):
    """Integer polynomial of an in-range term: sums and products stay
    structural, every other subterm is an atom keyed by its 64-bit form."""
    if isinstance(t, str):
        if t.lstrip("-").isdigit():
            v = int(t)
            return {(): v} if v else {}
        return atom("v:" + t)
    h, *k = t
    if h == "+":
        return zadd(ipoly(k[0], memo), ipoly(k[1], memo))
    if h == "-":
        return zadd(ipoly(k[0], memo), ipoly(k[1], memo), -1)
    if h == "neg":
        return zadd({}, ipoly(k[0], memo), -1)
    if h == "*":
        return zmul(ipoly(k[0], memo), ipoly(k[1], memo))
    return atom("n:" + key_of(poly(t, memo)))


def zadd(a, b, k=1):
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, 0) + k * c
        if out[m] == 0:
            del out[m]
    return out


def zmul(a, b):
    out = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = mono_mul(m1, m2)
            out[m] = out.get(m, 0) + c1 * c2
            if out[m] == 0:
                del out[m]
        if len(out) > LIMIT:
            raise TooBig
    return out


def zkey(t, memo):
    return repr(sorted(zpoly(t, memo).items()))


def pyatom(h, args, memo):
    if h == "pyite" and zkey(args[1], memo) == zkey(args[2], memo):
        return None
    if h in ("pycall", "pyidx"):
        return atom(f"{h}:{args[0]}(" + ",".join(zkey(x, memo) for x in args[1:]) + ")")
    return atom(f"{h}(" + ",".join(zkey(x, memo) for x in args) + ")")


def zpoly(t, memo):
    if isinstance(t, str):
        if t.lstrip("-").isdigit():
            v = int(t)
            return {(): v} if v else {}
        return atom("v:" + t)
    s = "z" + repr(t)
    if s in memo:
        return memo[s]
    h, *k = t
    if h == "+":
        r = zadd(zpoly(k[0], memo), zpoly(k[1], memo))
    elif h == "-":
        r = zadd(zpoly(k[0], memo), zpoly(k[1], memo), -1)
    elif h == "neg":
        r = zadd({}, zpoly(k[0], memo), -1)
    elif h == "~":
        r = zadd(zadd({}, zpoly(k[0], memo), -1), {(): -1})
    elif h == "*":
        r = zmul(zpoly(k[0], memo), zpoly(k[1], memo))
    elif h == "py<<":
        if not 0 <= int(k[1]) < 100000:
            raise TooBig  # negative: Python raises (found by clear/nf_fuzz.py); huge: as clear/nf.id
        r = zmul(zpoly(k[0], memo), {(): 1 << int(k[1])})
    elif h in PYATOM:
        r = pyatom(h, k, memo)
        if r is None:
            r = zpoly(k[1], memo)
    elif h in ("&", "|", "^"):
        ka, kb = zkey(k[0], memo), zkey(k[1], memo)
        r = atom(f"z{h}(" + ",".join(sorted((ka, kb))) + ")")
    else:
        raise TooBig  # not a Python operator
    memo[s] = r
    return r


def nfkey(t):
    """Canonical key of a parsed term, or None when it is too large."""
    try:
        return key_of(poly(t, {}))
    except (TooBig, RecursionError, MemoryError):
        return None  # the solver decides it instead
