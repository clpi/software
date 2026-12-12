"""Concrete semantics shared by the deciders (no solver import): eval's
semantics, with idx and call given one fixed interpretation, which is a
valid interpretation of an uninterpreted function."""

import zlib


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


M64 = (1 << 64) - 1


def wrap(v):
    v &= M64
    return v - (1 << 64) if v >> 63 else v


def mix(x):
    x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9 & M64
    x = (x ^ (x >> 27)) * 0x94D049BB133111EB & M64
    return x ^ (x >> 31)


class Missing(Exception):
    pass


def ev(t, env, cnt):
    """eval's semantics; idx and call get one fixed interpretation, which
    is a valid interpretation of an uninterpreted function."""
    cnt[0] += 1
    if isinstance(t, str):
        if t.lstrip("-").isdigit():
            return wrap(int(t))
        if t not in env:
            raise Missing(t)
        return env[t]
    h, *k = t
    if h == "py":
        return wrap(evz(k[0], env, cnt))
    if h == "idx":
        return mix(zlib.crc32(k[0].encode()) ^ (ev(k[1], env, cnt) & M64)) & 0xFFFF
    if h == "call":
        acc = mix(zlib.crc32(k[0].encode()))
        for x in k[1:]:
            acc = mix(acc ^ (ev(x, env, cnt) & M64))
        return acc & 0xFFFF
    a = [ev(x, env, cnt) for x in k]
    if h == "+":
        return wrap(a[0] + a[1])
    if h == "*":
        return wrap(a[0] * a[1])
    if h == "-":
        return wrap(a[0] - a[1])
    if h == "neg":
        return wrap(-a[0])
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
    if h == "&":
        return wrap(a[0] & a[1])
    if h == "|":
        return wrap(a[0] | a[1])
    if h == "^":
        return wrap(a[0] ^ a[1])
    if h == "~":
        return wrap(~a[0])
    if h in CMP64:
        return int(CMP64[h](a[0], a[1]))
    if h == "ult":
        return int((a[0] & M64) < (a[1] & M64))
    if h == "ite":
        return a[1] if a[0] != 0 else a[2]
    raise ValueError(h)


# Comparisons on 64-bit signed values give 0 or 1; ult compares the
# same bits unsigned; (ite c a b) is a when c is not zero, else b.
CMP64 = {"lt": lambda x, y: x < y, "le": lambda x, y: x <= y,
         "eq": lambda x, y: x == y, "ne": lambda x, y: x != y}




PYCMP = {"<": lambda a, b: a < b, "<=": lambda a, b: a <= b, ">": lambda a, b: a > b,
         ">=": lambda a, b: a >= b, "==": lambda a, b: a == b, "!=": lambda a, b: a != b}


def evz(t, env, cnt):
    """A Python expression over the integers. Division or remainder by
    zero, which raises in Python, gets one fixed value of its dividend:
    any two terms that raise on the same inputs agree there."""
    cnt[0] += 1
    if isinstance(t, str):
        if t.lstrip("-").isdigit():
            return int(t)
        if t not in env:
            raise Missing(t)
        return env[t]
    h, *k = t
    if h in ("pycall", "pyidx"):
        acc = mix(zlib.crc32((h + k[0]).encode()))
        for x in k[1:]:
            acc = mix(acc ^ (evz(x, env, cnt) & M64))
        return acc & 0xFFFF
    a = [evz(x, env, cnt) for x in k]
    if h == "+":
        return a[0] + a[1]
    if h == "-":
        return a[0] - a[1]
    if h == "*":
        return a[0] * a[1]
    if h == "neg":
        return -a[0]
    if h == "~":
        return ~a[0]
    if h == "py<<":
        return a[0] << int(k[1])
    if h == "py<<v":
        return a[0] << a[1] if 0 <= a[1] < 4096 else (mix(a[1] & M64) & 0xFFFF)
    if h == "py>>":
        return a[0] >> a[1] if a[1] >= 0 else (mix(a[1] & M64) & 0xFFFF)
    if h in ("py//", "py%"):
        if a[1] == 0:
            return mix(zlib.crc32(h.encode()) ^ (a[0] & M64)) & 0xFFFF
        return a[0] // a[1] if h == "py//" else a[0] % a[1]
    if h == "&":
        return a[0] & a[1]
    if h == "|":
        return a[0] | a[1]
    if h == "^":
        return a[0] ^ a[1]
    if h.startswith("pycmp"):
        return int(PYCMP[h[5:]](a[0], a[1]))
    if h == "pyite":
        return a[1] if a[0] != 0 else a[2]
    raise ValueError(h)
