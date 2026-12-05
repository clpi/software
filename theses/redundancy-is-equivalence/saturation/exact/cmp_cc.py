"""Do gcc and clang already find the rewrites synth.py proves?

For every component synth.py rewrote whose terms hold no calls, both the
original term and the rewritten one are emitted as C functions with
exactly the term language's 64-bit semantics (wrapping + - * <<, signed
>>, Idol's floor division and non-negative remainder through helpers
written from sem.ev, 0/1 comparisons, ite as ?:). Each input keeps the
type the unit gave it (a C variable its C type, an Idol variable int64),
so the compiler knows exactly the ranges the proof used. Both functions
are compiled at -O2 by gcc and by clang, and their instructions counted.

A component where the rewritten function compiles to fewer instructions
is a rewrite the compiler did not find on its own; equal counts mean the
compiler already makes it. The same C file also runs both functions on
random inputs of each type and requires equal results, a check
independent of the proofs.

Usage: python3 cmp_cc.py SYNTH.json OUT.json IDOL_LIB C_ROOT ...
"""

import json
import os
import random
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from sem import parse  # noqa: E402
from units import collect_cached as collect_all  # noqa: E402

CT = {"u8": "uint8_t", "u16": "uint16_t", "u32": "uint32_t", "u64": "uint64_t", "i8": "int8_t",
      "i16": "int16_t", "i32": "int32_t", "i64": "int64_t"}
RANGE = {"u8": (0, 255), "u16": (0, 65535), "u32": (0, 2**32 - 1), "u64": (0, 2**64 - 1),
         "i8": (-128, 127), "i16": (-32768, 32767), "i32": (-2**31, 2**31 - 1), "i64": (-2**63, 2**63 - 1)}

PRE = r"""#include <stdint.h>
/* Idol's division: the remainder is never negative (0 <= r < |y|), the
   quotient is (x - r) / y, and both are 0 when y is 0. Written as C's
   truncating / and % with a fix-up, the spelling compilers optimize best
   of those tried (an earlier spelling through unsigned magnitudes cost
   gcc up to three times the instructions and would have flattered the
   rewrites). y = -1 is split out because C leaves INT64_MIN / -1 undefined. */
static inline int64_t RM(int64_t x, int64_t y) {
    if (y == 0 || y == -1) return 0;
    int64_t r = x % y;
    if (r < 0) r = (int64_t)((uint64_t)r + (y < 0 ? (uint64_t)0 - (uint64_t)y : (uint64_t)y));
    return r;
}
static inline int64_t QT(int64_t x, int64_t y) {
    if (y == 0) return 0;
    if (y == -1) return (int64_t)((uint64_t)0 - (uint64_t)x);
    int64_t q = x / y, r = x % y;
    if (r < 0) q = y > 0 ? q - 1 : q + 1;
    return q;
}
"""

# A second spelling: for y > 0, the quotient from the sign of x (which some
# compilers turn into fewer instructions for powers of two), the remainder
# as x - y * q. Every function is compiled with each spelling and its
# smallest count kept, so the compilers get their best case, never ours.
PRE2 = PRE.replace("static inline int64_t RM(", "static inline int64_t RM0(").replace(
    "static inline int64_t QT(", "static inline int64_t QT0(") + r"""
static inline int64_t QT(int64_t x, int64_t y) {
    if (y > 0) return x >= 0 ? x / y : -((-(x + 1)) / y) - 1;
    return QT0(x, y);
}
static inline int64_t RM(int64_t x, int64_t y) {
    if (y > 0) return (int64_t)((uint64_t)x - (uint64_t)QT(x, y) * (uint64_t)y);
    return RM0(x, y);
}
"""
SPELLINGS = (PRE, PRE2)


class Skip(Exception):
    pass


def cname(v):
    return "v_" + re.sub(r"[^A-Za-z0-9_]", "_", v)


def to_c(t):
    if isinstance(t, str):
        if t.lstrip("-").isdigit():
            v = int(t) & ((1 << 64) - 1)
            return f"((int64_t){v}ULL)"
        return cname(t)
    h, *k = t
    if h in ("call", "idx", "pycall", "pyidx", "py", "pyite"):
        raise Skip(h)
    a = [to_c(x) for x in k]
    U = lambda x: f"(uint64_t)({x})"  # noqa: E731
    if h in ("+", "-", "*"):
        return f"((int64_t)({U(a[0])} {h} {U(a[1])}))"
    if h == "neg":
        return f"((int64_t)((uint64_t)0 - {U(a[0])}))"
    if h in ("&", "|", "^"):
        return f"(({a[0]}) {h} ({a[1]}))"
    if h == "~":
        return f"(~({a[0]}))"
    if h == "<<":
        return f"((int64_t)({U(a[0])} << (({a[1]}) & 63)))"
    if h == ">>":
        return f"(({a[0]}) >> (({a[1]}) & 63))"
    if h == "//":
        return f"QT({a[0]}, {a[1]})"
    if h == "%":
        return f"RM({a[0]}, {a[1]})"
    if h in ("lt", "le", "eq", "ne"):
        op = {"lt": "<", "le": "<=", "eq": "==", "ne": "!="}[h]
        return f"((int64_t)(({a[0]}) {op} ({a[1]})))"
    if h == "ult":
        return f"((int64_t)({U(a[0])} < {U(a[1])}))"
    if h == "ite":
        return f"((({a[0]}) != 0) ? ({a[1]}) : ({a[2]}))"
    raise Skip(h)


def free(t, acc):
    if isinstance(t, str):
        if not t.lstrip("-").isdigit():
            acc.add(t)
    else:
        for x in t[1:]:
            free(x, acc)
    return acc


def count(obj, compiler):
    """Instructions per function symbol in an object file."""
    out = subprocess.run(["objdump", "-d", "--no-show-raw-insn", obj], capture_output=True, text=True).stdout
    n, cur = {}, None
    for line in out.split("\n"):
        m = re.match(r"^[0-9a-f]+ <([^>]+)>:", line)
        if m:
            cur = m.group(1)
            n[cur] = 0
        elif cur and re.match(r"^\s+[0-9a-f]+:\s+\S", line):
            ins = line.split(":", 1)[1].strip()
            if ins and not ins.startswith(("nop", "data16", "cs nop", "xchg   %ax,%ax")) and "nop" not in ins.split()[0]:
                n[cur] += 1
    return n


def main():
    synth_p, out_p, idol = sys.argv[1:4]
    croots = sys.argv[4:]
    S = json.load(open(synth_p))
    units, _ = collect_all(idol, croots, [])
    types = {f"{u.lang} {u.site}": (u.types if u.lang == "c" else {}) for u in units}
    rng = random.Random(0xCC)
    funcs, tests, rows = [], [], []
    for n, r in enumerate(S["rewrites"]):
        site = r["site"].rsplit(":", 1)[0]
        ty = types.get(site, {})
        try:
            a, b = parse(r["before"]), parse(r["after"])
            ca, cb = to_c(a), to_c(b)
        except (Skip, IndexError):
            continue
        vs = sorted(free(a, set()) | free(b, set()))
        if len(vs) > 12:
            continue
        doms = {v: ty.get(v, "i64") for v in vs}
        params = ", ".join(f"{CT.get(doms[v], 'int64_t')} {cname(v)}" for v in vs) or "void"
        funcs.append(f"__attribute__((noinline)) int64_t before_{n}({params}) {{ return {ca}; }}")
        funcs.append(f"__attribute__((noinline)) int64_t after_{n}({params}) {{ return {cb}; }}")
        vals = []
        for _ in range(200):
            row = []
            for v in vs:
                lo, hi = RANGE.get(doms[v], RANGE["i64"])
                row.append(rng.choice([lo, hi, 0, 1, rng.randint(lo, hi), rng.randint(max(lo, -300), min(hi, 300))]))
            vals.append(row)
        tests.append((n, vs, doms, vals))
        rows.append({"n": n, "site": r["site"], "domains": doms})
    # the functions alone are what gets counted; the test driver is a second file
    fsrcs = [p + "\n".join(funcs) + "\n" for p in SPELLINGS]
    dsrc = "#include <stdint.h>\n#include <stdio.h>\n"
    body = "int main(void) {\n  long bad = 0;\n"
    for n, vs, doms, vals in tests:
        ps = ", ".join(CT.get(doms[v], "int64_t") for v in vs) or "void"
        dsrc += f"int64_t before_{n}({ps});\nint64_t after_{n}({ps});\n"
        if not vs:
            body += f"  if (before_{n}() != after_{n}()) bad++;\n"
            continue
        lit = lambda x: f"(uint64_t){x}ULL" if x >= 0 else f"(uint64_t)({x + (1 << 64)}ULL)"  # noqa: E731
        dsrc += f"static const uint64_t T{n}[{len(vals)}][{len(vs)}] = {{" + ",".join(
            "{" + ",".join(lit(x) for x in row) + "}" for row in vals) + "};\n"
        args = ", ".join(f"({CT.get(doms[v], 'int64_t')})T{n}[i][{j}]" for j, v in enumerate(vs))
        body += f"  for (int i = 0; i < {len(vals)}; i++) if (before_{n}({args}) != after_{n}({args})) bad++;\n"
    dsrc += body + '  printf("%ld\\n", bad);\n  return 0;\n}\n'
    res = {"components": len(rows)}
    with tempfile.TemporaryDirectory() as d:
        df = os.path.join(d, "drive.c")
        open(df, "w").write(dsrc)
        for cc in ("gcc", "clang"):
            cnt, bad = {}, 0
            for k, fsrc in enumerate(fsrcs):
                cf, obj = os.path.join(d, f"cmp{k}.c"), os.path.join(d, f"{cc}{k}.o")
                open(cf, "w").write(fsrc)
                subprocess.run([cc, "-O2", "-c", cf, "-o", obj, "-w"], check=True)
                for f, c in count(obj, cc).items():
                    cnt[f] = min(c, cnt.get(f, c))
                exe = os.path.join(d, f"{cc}{k}.out")
                subprocess.run([cc, "-O2", obj, df, "-o", exe, "-w"], check=True)
                bad += int(subprocess.run([exe], capture_output=True, text=True, timeout=600).stdout.strip())
            tb = ta = fewer = same = more = 0
            for row in rows:
                x, y = cnt.get(f"before_{row['n']}"), cnt.get(f"after_{row['n']}")
                if x is None or y is None:
                    continue
                row[cc] = [x, y]
                tb += x
                ta += y
                fewer += y < x
                same += y == x
                more += y > x
            res[cc] = {"instructions_before": tb, "instructions_after": ta, "rewrite_fewer": fewer,
                       "same": same, "rewrite_more": more, "random_input_disagreements": bad,
                       "version": subprocess.run([cc, "--version"], capture_output=True, text=True).stdout.split("\n")[0]}
    # The selection a compiler-aware pass makes: keep a rewrite only where
    # neither compiler counts more instructions after it than before.
    keep = [x for x in rows if "gcc" in x and "clang" in x
            and x["gcc"][1] <= x["gcc"][0] and x["clang"][1] <= x["clang"][0]]
    res["selected"] = {"kept": len(keep), "dropped": sum(1 for x in rows if "gcc" in x) - len(keep)}
    for cc in ("gcc", "clang"):
        res["selected"][cc] = {"before": sum(x[cc][0] for x in rows if cc in x),
                               "after": sum(min(x[cc][0], x[cc][1]) if x in keep else x[cc][0]
                                            for x in rows if cc in x),
                               "fewer": sum(x[cc][1] < x[cc][0] for x in keep), "more": 0}
    for x in rows:
        x["kept"] = x in keep
    for lang in ("idol", "c"):
        rs = [x for x in rows if x["site"].startswith(lang + " ") and "gcc" in x]
        res[lang] = {cc: {"components": len(rs), "before": sum(x[cc][0] for x in rs), "after": sum(x[cc][1] for x in rs),
                          "fewer": sum(x[cc][1] < x[cc][0] for x in rs), "more": sum(x[cc][1] > x[cc][0] for x in rs)}
                     for cc in ("gcc", "clang")}
    json.dump({"stats": res, "rows": rows}, open(out_p, "w"), indent=1)
    print(json.dumps(res, indent=1))


if __name__ == "__main__":
    main()
