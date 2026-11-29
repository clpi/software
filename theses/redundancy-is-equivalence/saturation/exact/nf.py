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


def key_of(p):
    return repr(canonical(p))


# Low bits and right shifts by constants, exactly:
#   x % 2^k  = x & (2^k - 1) = low_k(x), the residue of x mod 2^k
#   x // 2^k = x >> k         = shr_k(x)   (Euclidean, positive divisor)
# low_k(x) depends only on x mod 2^k, so its key is x's canonical form
# modulo 2^k, where any low_j(q) with j >= k counts as q (it is
# congruent to q mod 2^k). shr_k(x) ignores x's low k bits, so its key
# is x - low_k(x).
INNER = {}


def reduce_mod(p, k):
    out = {}
    for m, c in p.items():
        term = const(c)
        for x, e in m:
            if x.startswith("low:") and int(x[4:x.index("(")]) >= k:
                f = INNER[x]
            else:
                f = atom(x)
            for _ in range(e):
                term = pmul(term, f)
        out = padd(out, term)
    return canonical(out, k)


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


def pow2(t):
    """k when t is the constant 2^k with 0 < k < 63, else None."""
    if isinstance(t, str) and t.isdigit():
        v = int(t)
        if v > 1 and v & (v - 1) == 0 and v.bit_length() - 1 < 63:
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
    elif h in ("|", "^"):
        a, b = poly(k[0], memo), poly(k[1], memo)
        conj = poly(("&", k[0], k[1]), memo)
        r = padd(padd(a, b), conj, -1 if h == "|" else -2)
    elif h == "%" and pow2(k[1]) is not None:
        r = low(poly(k[0], memo), pow2(k[1]))
    elif h == "//" and pow2(k[1]) is not None:
        r = shr(poly(k[0], memo), pow2(k[1]))
    elif h == ">>" and isconst(k[1]):
        r = shr(poly(k[0], memo), int(k[1]) & 63)
    elif h == "&" and isconst(k[1]) and pow2(str((int(k[1]) & (MOD - 1)) + 1)) is not None:
        r = low(poly(k[0], memo), pow2(str(int(k[1]) + 1)))
    elif h == "&" and isconst(k[0]) and pow2(str((int(k[0]) & (MOD - 1)) + 1)) is not None:
        r = low(poly(k[1], memo), pow2(str(int(k[0]) + 1)))
    elif h == "&":
        a, b = poly(k[0], memo), poly(k[1], memo)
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


def nfkey(t):
    """Canonical key of a parsed term, or None when it is too large."""
    try:
        return key_of(poly(t, {}))
    except TooBig:
        return None
