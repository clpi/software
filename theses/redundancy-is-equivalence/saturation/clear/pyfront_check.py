"""Check clear/pyfront_main.id, the Python front end written in Idol,
against CPython and exact/units.py's Python front end, stage by stage, on
every .py file of the pinned idol-lib and on fuzzed Python files.

1. Tokens: every file's tokens from the Idol tokenizer equal CPython's
   tokenize (an f-string is one token, as CPython 3.11 had it; comments and
   blank-line newlines dropped), kind and text.
2. Trees: every file's ast.dump from the Idol parser equals
   ast.dump(ast.parse(text)) of CPython 3.13, character for character
   (constant reprs, escapes, the printable table, floats, big integers).
3. Rows: the whole front end, as collect_all(None, [], [root]) writes it:
   every function's statements after units.pyir (S), every unit run
   (inlined helpers, loops, unrolling, the for-in counters, qualified
   calls named by the crc32 of repr(ast.dump(f))), read inputs, the size
   filters and the wrap as (py t). Every component must come out the
   same, and the loop ids and unit counts too.
4. A fuzz: random Python modules (every statement and expression form
   CPython 3.13 parses, f-strings with conversions, specs, nested fields
   and = debugging, escapes, bytes, numbers of every base, floats and
   complex, big integers) and random functions in pyir's subset (integer
   arithmetic, shifts by constants and by variables, floor division and
   remainder, bitwise operators on negative and big values, compares,
   ternaries, reads, helpers pure and impure, range loops a constant
   decides and loops over data, for-in loops, while loops, stores,
   effects, early returns, nested functions and methods, names defined
   twice) go through stages 1 to 3 in both. Names include ones CPython
   keeps as their NFKC form, and a function's names are sometimes written
   in another spelling with the same form (a parameter x used as ｘ).
5. Tables: the Unicode tables pyfront_main.id carries (non-printable code
   points; NFKC's decompositions, combining classes and composites for
   identifiers) equal the ones this CPython's unicodedata gives.

usage: pyfront_check.py IDOL PYFRONT.id IDOL_LIB OUT.json [SEED]
PYFRONT.id is clear/replay.id's library, idolfront_main.id and
idolunits_main.id (each cut at its driver, idolunits_main.id also at its
fold), then pyfront_main.id.
"""
import ast
import io
import itertools
import json
import os
import random
import subprocess
import sys
import tempfile
import time
import tokenize
import warnings

# the corpus and the fuzz hold escapes CPython warns about (\q, \777)
warnings.simplefilter("ignore", SyntaxWarning)

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "exact"))
import units  # noqa: E402

SKIP = (".git", "node_modules", "target", "__pycache__")


def walk(root):
    for d, ds, fs in os.walk(root):
        ds[:] = sorted(x for x in ds if x not in SKIP)
        for fn in sorted(fs):
            if fn.endswith(".py"):
                path = os.path.join(d, fn)
                yield path, os.path.relpath(path, os.path.dirname(root))


def read(path):
    return open(path, encoding="utf-8", errors="replace").read()


def frames(root):
    return b"".join(b"\x01" + rel.encode() + b"\n" + read(path).encode() for path, rel in walk(root))


def run_idol(idol, prog, mode, blob):
    t0 = time.time()
    p = subprocess.run([idol, "run", prog], input=mode.encode() + b"\n" + blob, capture_output=True)
    return p, time.time() - t0


def per_file(text):
    files, cur, total = {}, None, None
    for line in text.split("\n"):
        if line.startswith("F "):
            cur = line[2:]
            files[cur] = []
        elif line.startswith("T "):
            total = line
        elif cur is not None and line != "":
            files[cur].append(line)
    return files, total


def esc(s):
    return s.replace("\\", "\\\\").replace("\n", "\\n")


KINDS = {"NAME": "N", "NUMBER": "U", "STRING": "S", "OP": "O", "NEWLINE": "L", "INDENT": "I",
         "DEDENT": "D", "ENDMARKER": "E"}


def ref_tokens(text):
    out, depth, start = [], 0, None
    lines = text.split("\n")
    for t in tokenize.generate_tokens(io.StringIO(text).readline):
        n = tokenize.tok_name[t.type]
        if n == "FSTRING_START":
            if depth == 0:
                start = t.start
            depth += 1
            continue
        if n == "FSTRING_END":
            depth -= 1
            if depth == 0:
                (l1, c1), (l2, c2) = start, t.end
                if l1 == l2:
                    s = lines[l1 - 1][c1:c2]
                else:
                    s = "\n".join([lines[l1 - 1][c1:]] + lines[l1:l2 - 1] + [lines[l2 - 1][:c2]])
                out.append("S " + esc(s))
            continue
        if depth > 0 or n in ("COMMENT", "NL"):
            continue
        k = KINDS[n]
        out.append(k + " " + ("" if k in "LIDE" else esc(t.string)))
    return out


def ref_files(root):
    toks, dumps = {}, {}
    for path, rel in walk(root):
        text = read(path)
        toks[rel] = ref_tokens(text)
        dumps[rel] = [ast.dump(ast.parse(text))]
    return toks, dumps


def show(s):
    if isinstance(s, list):
        return "(list" + "".join(" " + show(x) for x in s) + ")"
    k = s[0]
    if k == "stop":
        return "stop"
    if k == "assign":
        return f"(assign {s[1]} {units.sexpr(s[2])})"
    if k == "store":
        return f"(store {s[1]} {units.sexpr(s[2])} {units.sexpr(s[3])})"
    if k == "if":
        return f"(if {units.sexpr(s[1])} {show(s[2])} {show(s[3])})"
    if k == "loop":
        return f"(loop {units.sexpr(s[1])} {show(s[2])})"
    if k == "return":
        return f"(return {units.sexpr(s[1])})"
    if k == "effect":
        return "(effect " + s[1] + "".join(" " + a for a in s[2]) + ")"
    raise ValueError(k)


def ref_rows(root):
    """collect_all(None, [], [root]), with every function's statements as
    emit_fn runs them, the loop ids and the counters started afresh."""
    emitted = []
    orig = units.emit_fn

    def emit(lang, site, ps, stmts, inline, out, types):
        if lang == "py":
            emitted.append(f"{site}\t{','.join(ps)}\t{show(stmts)}")
        return orig(lang, site, ps, stmts, inline, out, types)

    units._LOOPIDS = itertools.count()
    units._PYCOUNTERS = itertools.count()
    units.emit_fn = emit
    t0 = time.time()
    try:
        out, stats = units.collect_all(None, [], [root])
    finally:
        units.emit_fn = orig
    secs = time.time() - t0
    end = next(units._LOOPIDS)
    # in the order units come out (a file can define a name twice, so two
    # units can share a site)
    rows = [(f"{u.lang} {u.site}:{k}", units.sexpr(t)) for u in out for k, t in u.comps.items()]
    counts = (f"components {len(rows)} py_files {stats['py_files']} fn {stats['py_fn_units']} "
              f"loop {stats['py_loop_units']} end {end}")
    return {"S": emitted, "rows": rows, "counts": counts, "seconds": round(secs, 2)}


def idol_rows(text):
    S, rows, totals = [], [], []
    for line in text.split("\n"):
        if line.startswith("S\t"):
            S.append(line[2:])
        elif line.startswith("U\t"):
            p = line.split("\t")
            rows.append((p[1], p[2]))
        elif line.startswith("T "):
            totals.append(line)
    return {"S": S, "rows": rows, "totals": totals}


def compare_rows(ref, mine):
    py, me = ref["rows"], [tuple(x) for x in mine["rows"]]
    same = sum(1 for a, b in zip(py, me) if a == b)
    tot = " ".join(mine["totals"])
    res = {
        "functions_python": len(ref["S"]), "functions_idol": len(mine["S"]),
        "functions_identical": sum(1 for a, b in zip(ref["S"], mine["S"]) if a == b),
        "components_python": len(py), "components_idol": len(me), "components_identical": same,
        "python_counts": ref["counts"], "idol_totals": mine["totals"],
        "counts_same": ("T " + ref["counts"]) in mine["totals"],
    }
    res["ok"] = (res["functions_identical"] == len(ref["S"]) == len(mine["S"]) and same == len(py) == len(me)
                 and res["counts_same"] and "errors 0" in tot)
    bad = [i for i, (a, b) in enumerate(zip(ref["S"], mine["S"])) if a != b]
    if bad:
        res["first_statement_difference"] = {"python": ref["S"][bad[0]][:2000], "idol": mine["S"][bad[0]][:2000]}
    d = [i for i, (a, b) in enumerate(zip(py, me)) if a != b]
    if d:
        a, b = py[d[0]], me[d[0]]
        res["first_difference"] = {"index": d[0], "python": [a[0], a[1][:2000]], "idol": [b[0], b[1][:2000]]}
    return res


def compare_files(ref, mine, total):
    same = sum(1 for f in ref if mine.get(f) == ref[f])
    res = {"files": len(ref), "identical": same, "items": sum(len(v) for v in ref.values()), "idol_total": total,
           "ok": same == len(ref) == len(mine) and total is not None and total.endswith("errors 0")}
    bad = [f for f in ref if mine.get(f) != ref[f]]
    if bad:
        a, b = ref[bad[0]], mine.get(bad[0], [])
        i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        res["first_difference"] = {"file": bad[0], "index": i, "python": [x[:1500] for x in a[i:i + 2]],
                                   "idol": [x[:1500] for x in b[i:i + 2]]}
    return res


def stages(idol, prog, root):
    """Stages 1 to 3 on every .py file under root."""
    blob = frames(root)
    rtoks, rdumps = ref_files(root)
    res, secs = {}, {}
    p, secs["tokens"] = run_idol(idol, prog, "tokens", blob)
    files, total = per_file(p.stdout.decode("utf-8", errors="replace"))
    res["tokens"] = compare_files(rtoks, files, total)
    if p.returncode != 0:
        res["tokens"]["stderr"] = p.stderr.decode(errors="replace")[-2000:]
    p, secs["trees"] = run_idol(idol, prog, "dump", blob)
    files, total = per_file(p.stdout.decode("utf-8", errors="replace"))
    res["trees"] = compare_files(rdumps, files, total)
    if p.returncode != 0:
        res["trees"]["stderr"] = p.stderr.decode(errors="replace")[-2000:]
    ref = ref_rows(root)
    p, secs["rows"] = run_idol(idol, prog, "rows", blob)
    res["rows"] = compare_rows(ref, idol_rows(p.stdout.decode("utf-8", errors="replace")))
    if p.returncode != 0:
        res["rows"]["stderr"] = p.stderr.decode(errors="replace")[-2000:]
    secs["rows_python"] = ref["seconds"]
    res["seconds"] = {k: round(v, 2) for k, v in secs.items()}
    return res


# ------------------------------------------------------------ tables
# The tables pyfront_main.id carries, generated here from CPython's own
# unicodedata (Unicode 15.1 in 3.13), and checked equal to the ones in the
# program: pnptable, the non-printable code points (str.isprintable), and
# the NFKC tables CPython normalizes a non-ASCII identifier with.
def table_ranges(cps):
    out, cps = [], sorted(cps)
    i = 0
    while i < len(cps):
        j = i
        while j + 1 < len(cps) and cps[j + 1] == cps[j] + 1:
            j += 1
        out.append(f"{cps[i]:x},{j - i:x};")
        i = j + 1
    return "".join(out)


def ident_chars():
    return [c for c in range(0x80, 0x110000) if ("a" + chr(c)).isidentifier()]


def nfkc_tables():
    import unicodedata as u
    hangul = range(0xAC00, 0xAC00 + 11172)
    dec = {}
    for c in ident_chars():
        d = u.normalize("NFKD", chr(c))
        if d != chr(c) and c not in hangul:
            dec[c] = [ord(x) for x in d]
    single = {c: v[0] for c, v in dec.items() if len(v) == 1}
    runs, cs, i = [], sorted(single), 0
    while i < len(cs):
        j = i
        while j + 1 < len(cs) and cs[j + 1] == cs[j] + 1 and single[cs[j + 1]] == single[cs[j]] + 1:
            j += 1
        runs.append(f"{cs[i]:x},{j - i:x},{single[cs[i]]:x};")
        i = j + 1
    mul = "".join(f"{c:x}," + ",".join(f"{x:x}" for x in v) + ";" for c, v in sorted(dec.items()) if len(v) > 1)
    marks = sorted(c for c in range(0x110000) if u.combining(chr(c)))
    ccc, i = [], 0
    while i < len(marks):
        j = i
        while j + 1 < len(marks) and marks[j + 1] == marks[j] + 1 and \
                u.combining(chr(marks[j + 1])) == u.combining(chr(marks[i])):
            j += 1
        ccc.append(f"{marks[i]:x},{j - i:x},{u.combining(chr(marks[i])):x};")
        i = j + 1
    cmp = []
    for c in range(0x110000):
        d = u.decomposition(chr(c))
        if d and not d.startswith("<"):
            ab = [int(x, 16) for x in d.split()]
            if len(ab) == 2 and u.normalize("NFC", chr(ab[0]) + chr(ab[1])) == chr(c):
                cmp.append((ab[0], ab[1], c))
    cmp = "".join(f"{a:x},{b:x},{c:x};" for a, b, c in sorted(cmp))
    return {"pkrun": "".join(runs), "pkmul": mul, "pkccc": "".join(ccc), "pkcmp": cmp}


def all_tables():
    t = nfkc_tables()
    t["pnptable"] = table_ranges(c for c in range(0x80, 0x110000) if not chr(c).isprintable())
    return t


def check_tables(prog):
    import re
    import unicodedata as u
    text = open(prog, encoding="utf-8").read()
    res = {"unicode": u.unidata_version}
    loaded = dict(re.findall(r'^    pkfields\("([^"]*)", ([0-3])\)$', text, re.M))
    for k, v in all_tables().items():
        if k == "pnptable":
            m = re.search("^    " + k + ':str = "([^"]*)"$', text, re.M)
            got = m.group(1) if m else None
        else:
            got = {b: a for a, b in loaded.items()}.get(str(("pkrun", "pkmul", "pkccc", "pkcmp").index(k)))
        res[k] = {"entries": v.count(";"), "same": got == v}
    res["ok"] = all(x["same"] for k, x in res.items() if isinstance(x, dict))
    return res


# ------------------------------------------------------------ fuzz
NAMES = ["a", "b", "c", "x", "y", "n", "acc", "total", "k", "v", "data", "out", "t", "h", "mask", "z", "w",
         "_p", "ünï", "café", "Δ", "self",
         # names CPython keeps as their NFKC form: compatibility letters,
         # a ligature, combining marks to compose and to reorder, Hangul
         # jamo, halfwidth kana with a voiced mark
         "\u212a", "\uff58", "\ufb01x", "e\u0301", "e\u0327\u0301", "e\u0301\u0327", "\u1100\u1161\u11a8",
         "\uff8a\uff9e", "\u212b", "\u2126", "\u1e9b\u0323", "\u00aa", "\u00b5", "\U0001d431", "\u2160",
         "a\u0308\u0304", "\u0391\u0301"]
INTS = ["0", "1", "2", "3", "7", "8", "31", "32", "63", "64", "255", "256", "4096", "4095", "65535",
        "0x7f", "0xFFFF_FFFF", "0o777", "0b1011", "1_000_000", "18446744073709551615", "2**64",
        "1208925819614629174706176", "340282366920938463463374607431768211455", "0xEDB88320", "00"]
FLOATS = ["1.0", "0.5", "1e-4", "1e-5", "1e16", "1e15", "123.456", "1_0.2_5", ".5", "5.", "1E+300", "2.5e-308",
          "0.1", "0.3", "9007199254740993.0", "1e22", "1e23", "4.35", "123456789012345678.0", "7e-10",
          "3.141592653589793", "0.000123", "1.5e-07", "6.02214076e23", "0.0", "1e400", "5e-324", "2.5e-320",
          "1.7976931348623157e308", "4.9406564584124654e-324", "2.2250738585072014e-308", "1e-310", "1_7e3_08"]
STRS = ["'a'", '"b"', "'it\\'s'", '"say \\"hi\\""', "'\\n\\t\\r\\\\'", "'\\x00\\x7f\\x80\\xff'", "'\\u00e9\\u2028'",
        "'\\U0001F600'", "'\\101\\7\\777'", "r'\\d+\\.'", "R\"\\n\"", "b'\\x00ab\\xff'", "rb'\\x'", "Br'q'",
        "u'uni'", "'''tri\nple'''", '"""doc"""', "'é ü ✓ \u0085'", "'\\ufeff\\uffff'", "\"'\"", "'\"'",
        "'\\'\"'", "'\\q\\%'", "''", "b''", "'''\\\n'''"]
FSTRS = ["f'{x}'", "f'{x!r}'", "f'{x!s:>10}'", "f'{x:{w}.{n}f}'", "f'{x = }'", "f'{x=!a}'", "f'{x=:08x}'",
         "f'a{{b}}c{x}'", "f'{\"q\"}'", "f'{a if b else c}'", "f'{x:}'", "f'{x!r:}'", "rf'\\d{x}'",
         "f'''{x}\n{y}'''", "f'{f\"{x}\"}'", "F'{x[1]:%Y}'", "f''", "f'{x}' 'y' f'{z}'", "'a' f'b'",
         "f'{ x , y }'", "f'{(lambda q: q)(x)}'", "f'{x:{\"<\"}5}'", "f'{\"\\N\"!r}' if 0 else 1", "f'{café=}'", "f'{ \u00fcn\u00ef = !r:>9}'", "f'{\u212a=}'",
         "f'{e\u0301 =}'"]


RESPELL = {"a": ["\uff41", "\u00aa", "\U0001d41a"], "b": ["\uff42", "\U0001d41b"], "n": ["\uff4e", "\u207f"],
           "x": ["\uff58", "\U0001d431"], "k": ["\uff4b"], "acc": ["\uff41cc", "a\uff43\uff43"],
           "data": ["d\u00aata"], "h": ["\u210e", "\uff48"]}


class PyGen:
    def __init__(self, r):
        self.r = r

    def pick(self, xs):
        return self.r.choice(xs)

    def name(self):
        return self.pick(NAMES)

    # expressions over the whole language
    def atom(self):
        r = self.r.random()
        if r < 0.25:
            return self.name()
        if r < 0.45:
            return self.pick(INTS)
        if r < 0.55:
            return self.pick(FLOATS) + self.pick(["", "", "j"])
        if r < 0.7:
            return " ".join(self.pick(STRS + STRS[:4]) for _ in range(self.r.randint(1, 2))) \
                if self.r.random() < 0.8 else self.pick(FSTRS)
        return self.pick(["None", "True", "False", "...", "()", "[]", "{}"])

    def expr(self, d=0):
        if d > 3 or self.r.random() < 0.3:
            return self.atom()
        e = lambda: self.expr(d + 1)  # noqa: E731
        k = self.r.randint(0, 24)
        if k == 0:
            return f"({e()} {self.pick(['+', '-', '*', '/', '//', '%', '**', '@', '<<', '>>', '&', '|', '^'])} {e()})"
        if k == 1:
            return f"({self.pick(['-', '+', '~', 'not '])}{e()})"
        if k == 2:
            ops = ["<", ">", "==", ">=", "<=", "!=", "in", "not in", "is", "is not"]
            return "(" + e() + "".join(f" {self.pick(ops)} {e()}" for _ in range(self.r.randint(1, 3))) + ")"
        if k == 3:
            return f"({e()} {self.pick(['and', 'or'])} {e()} {self.pick(['and', 'or'])} {e()})"
        if k == 4:
            return f"({e()} if {e()} else {e()})"
        if k == 5:
            return f"(lambda {self.pick(['', 'q', 'q, r=1', '*a, **k', 'q, /, r, *, s=2'])}: {e()})"
        if k == 6:
            return f"{self.name()}({', '.join(self.arg(d) for _ in range(self.r.randint(0, 3)))})"
        if k == 7:
            return f"{self.name()}.{self.name()}"
        if k == 8:
            return f"{self.name()}[{self.slice(d)}]"
        if k == 9:
            return "[" + ", ".join(self.pick([e(), "*" + self.name()]) for _ in range(self.r.randint(0, 3))) + "]"
        if k == 10:
            return "(" + ", ".join(e() for _ in range(self.r.randint(1, 3))) + ",)"
        if k == 11:
            return "{" + ", ".join(self.pick([f"{e()}: {e()}", "**" + self.name()]) for _ in range(self.r.randint(1, 3))) + "}"
        if k == 12:
            return "{" + ", ".join(self.pick([e(), "*" + self.name()]) for _ in range(self.r.randint(1, 3))) + "}"
        if k == 13:
            return f"[{e()} for {self.target()} in {e()}{self.ifs(d)}]"
        if k == 14:
            return f"{{{e()} for {self.name()} in {e()}{self.ifs(d)} for {self.name()} in {e()}}}"
        if k == 15:
            return f"{{{e()}: {e()} for {self.target()} in {e()}{self.ifs(d)}}}"
        if k == 16:
            return f"({e()} for {self.name()} in {e()}{self.ifs(d)})"
        if k == 17:
            return f"({self.name()} := {e()})"
        if k == 18:
            return self.pick(FSTRS)
        if k == 19:
            return f"{self.name()}({e()} for {self.name()} in {e()})"
        if k == 20:
            return f"{e()}.{self.name()}({self.arg(d)})[{self.pick(['0', '-1', 'i'])}]"
        if k == 21:
            return f"(yield {e()})" if self.r.random() < 0.5 else f"(yield from {e()})"
        if k == 22:
            return f"(await {e()})"
        if k == 23:
            return f"{self.pick(STRS)}.join({e()})"
        return f"{e()} {self.pick(['+', '*'])} {e()}"

    def ifs(self, d):
        return "".join(f" if {self.expr(d + 1)}" for _ in range(self.r.randint(0, 2)))

    def arg(self, d):
        k = self.r.randint(0, 5)
        if k == 0:
            return "*" + self.name()
        if k == 1:
            return "**" + self.name()
        if k == 2:
            return f"{self.pick(['key', 'sep', 'n'])}={self.expr(d + 1)}"
        return self.expr(d + 1)

    def slice(self, d):
        parts = [self.pick(["", self.expr(d + 1)]) + ":" + self.pick(["", self.expr(d + 1)])
                 + self.pick(["", ":", ":" + self.expr(d + 1)]), self.expr(d + 1), "*" + self.name()]
        k = self.r.randint(1, 2)
        s = ", ".join(self.pick(parts) for _ in range(k))
        return s + ("," if k == 1 and self.r.random() < 0.2 else "")

    def target(self):
        return self.pick([self.name(), f"{self.name()}, {self.name()}", f"({self.name()}, *{self.name()})",
                          f"[{self.name()}, ({self.name()}, {self.name()})]", f"{self.name()}.{self.name()}",
                          f"{self.name()}[{self.pick(['0', 'i', '1:2'])}]"])

    def simple(self):
        k = self.r.randint(0, 17)
        if k == 0:
            return f"{self.target()} = {self.expr()}"
        if k == 1:
            return f"{self.name()} = {self.name()} = {self.expr()}"
        if k == 2:
            return f"{self.target()} {self.pick(['+=', '-=', '*=', '/=', '//=', '%=', '**=', '<<=', '>>=', '&=', '|=', '^=', '@='])} {self.expr()}"
        if k == 3:
            return f"{self.pick([self.name(), '(' + self.name() + ')', self.name() + '.a'])}: {self.expr()}" + \
                self.pick(["", " = " + self.expr()])
        if k == 4:
            return self.expr()
        if k == 5:
            return self.pick(["pass", "break", "continue"])
        if k == 6:
            return "return" + self.pick(["", " " + self.expr(), " " + self.expr() + ", " + self.expr()])
        if k == 7:
            return "raise" + self.pick(["", " " + self.expr(), f" {self.expr()} from {self.expr()}"])
        if k == 8:
            return self.pick(["global ", "nonlocal "]) + ", ".join(self.name() for _ in range(self.r.randint(1, 3)))
        if k == 9:
            return "del " + ", ".join(self.target() for _ in range(self.r.randint(1, 2)))
        if k == 10:
            return "assert " + self.expr() + self.pick(["", ", " + self.expr()])
        if k == 11:
            return "import " + ", ".join(self.pick(["os", "os.path", "a.b.c as d", "x as y"]) for _ in range(self.r.randint(1, 2)))
        if k == 12:
            return f"from {self.pick(['', '.', '..', '...', '....', '. '])}{self.pick(['m', 'a.b', ''])} import " + \
                self.pick(["*", "x", "x as y, z", "(a,\n    b as c,\n)"])
        if k == 13:
            return f"{self.target()} = yield {self.expr()}"
        if k == 14:
            return "*" + self.name() + ", " + self.name() + " = " + self.expr()
        if k == 15:
            return self.expr() + "; " + self.expr()
        if k == 16:
            return f"{self.name()} = await {self.expr()}"
        return f"print({self.pick(FSTRS)})"

    def block(self, ind, d, n=None):
        lines = []
        for _ in range(n or self.r.randint(1, 3)):
            lines.extend(self.stmt(ind, d))
        return lines

    def stmt(self, ind, d):
        p = "    " * ind
        if d > 2 or self.r.random() < 0.5:
            s = self.simple()
            if s.startswith("from") and "(" in s and "*" not in s:
                return [p + x.lstrip() if i else p + x for i, x in enumerate(s.split("\n"))]
            if s.startswith("from") and "(" not in s and self.r.random() < 0.3:
                return [p + s + "  # trailing"]
            return [p + s]
        k = self.r.randint(0, 11)
        b = lambda: self.block(ind + 1, d + 1)  # noqa: E731
        hd = p
        if k == 0:
            out = [hd + f"if {self.expr()}:"] + b()
            for _ in range(self.r.randint(0, 2)):
                out += [p + f"elif {self.expr()}:"] + b()
            if self.r.random() < 0.5:
                out += [p + "else:"] + b()
            return out
        if k == 1:
            return [hd + f"while {self.expr()}:"] + b() + ([p + "else:"] + b() if self.r.random() < 0.3 else [])
        if k == 2:
            return [hd + f"{self.pick(['', 'async '])}for {self.target()} in {self.expr()}:"] + b() + \
                ([p + "else:"] + b() if self.r.random() < 0.3 else [])
        if k == 3:
            out = [hd + "try:"] + b()
            star = self.pick(["", "*"]) if self.r.random() < 0.3 else ""
            for _ in range(self.r.randint(1 if star else 0, 2)):
                out += [p + f"except{star} {self.pick(['E', '(A, B)', 'E as e', '(A, B) as e'])}:"] + b()
            if not star and self.r.random() < 0.4:
                out += [p + "except:"] + b()
            if self.r.random() < 0.4 and len(out) > 2:
                out += [p + "else:"] + b()
            if self.r.random() < 0.5 or len(out) == 1 + len(b()):
                out += [p + "finally:"] + b()
            if not any(x.strip().startswith(("except", "finally")) for x in out):
                out += [p + "finally:"] + b()
            return out
        if k == 4:
            items = self.pick(["a", "a as b", "a as (b, c), d", "(a, b)", "(a as b, c as d,)", "open(f) as g",
                               "(a)", "(\n        a as b,\n        c,\n    )"])
            head = f"{self.pick(['', 'async '])}with {items}:"
            hl = head.split("\n")
            return [hd + hl[0]] + hl[1:-1] + ([p + hl[-1].lstrip()] if len(hl) > 1 else []) + b()
        if k in (5, 6):
            decs = [p + "@" + self.pick(["dec", "a.b", "f(1)", "x[0]", "(lambda f: f)"]) for _ in range(self.r.randint(0, 2))]
            params = self.pick(["", "a", "a, b=1", "*args", "**kw", "a, /, b", "a, *, b, c=2", "self, *a, k=1, **kw",
                                "a: int, b: 'str' = 'x'", "*, a", "a=lambda: 1, b=[1, 2]", "a, b, /, c=3, *d, e, f=4, **g"])
            ret = self.pick(["", " -> int", " -> 'X'"])
            return decs + [hd + f"{self.pick(['', '', 'async '])}def {self.name()}({params}){ret}:"] + b()
        if k == 7:
            decs = [p + "@dec"] if self.r.random() < 0.3 else []
            return decs + [hd + f"class {self.name()}{self.pick(['', '()', '(A)', '(A, metaclass=M)', '(*bases, **kw)'])}:"] + b()
        if k == 8:
            return [hd + f"if {self.expr()}: {self.simple()}"]
        if k == 9:
            return [hd + f"def {self.name()}(): return {self.expr()}"]
        if k == 10:
            return [hd + "x = (1 +", p + "     2)", p + "y = [", p + "    1,", p + "]", p + "z = 1 + \\", p + "    2"]
        return [hd + f"while {self.expr()}: {self.simple()}; {self.simple()}"]

    # functions in pyir's subset
    def iatom(self, vs):
        r = self.r.random()
        if r < 0.5:
            return self.pick(vs)
        if r < 0.7:
            return self.pick(["0", "1", "2", "3", "5", "7", "8", "13", "31", "255", "65535", "4294967295",
                              "18446744073709551615", "1208925819614629174706176", "True", "False", "0x9E3779B9"])
        if r < 0.85:
            return f"{self.pick(['t', 'data', 'tab'])}[{self.pick(vs)}]"
        return f"{self.pick(['h', 'g', 'imp', 'len', 'abs'])}({self.pick(vs)}, {self.pick(vs)})"

    def iexpr(self, vs, d=0):
        if d > 2 or self.r.random() < 0.3:
            return self.iatom(vs)
        e = lambda: self.iexpr(vs, d + 1)  # noqa: E731
        k = self.r.randint(0, 9)
        if k <= 2:
            return f"({e()} {self.pick(['+', '-', '*', '//', '%', '&', '|', '^', '+', '^', '&'])} {e()})"
        if k == 3:
            return f"({e()} {self.pick(['<<', '>>'])} {self.pick(['1', '3', '7', '13', '255', '256', self.pick(vs)])})"
        if k == 4:
            return f"({self.pick(['-', '~', '+', 'not '])}{e()})"
        if k == 5:
            return f"({e()} {self.pick(['<', '<=', '>', '>=', '==', '!='])} {e()})"
        if k == 6:
            return f"({e()} if {e()} else {e()})"
        if k == 7:
            return f"(h({e()}, {e()}))"
        if k == 8:
            return f"({e()} {self.pick(['/', '**', 'and', 'or', '<', 'in'])} {e()} {self.pick(['', '< 3'])})"
        return f"({self.pick(['7', '1', '-5', '0'])} {self.pick(['//', '%'])} {self.pick(['0', '(1 - 1)', '-3', '2'])})"

    def cexpr(self, v):
        """A constant-folding step: v and the counter i only."""
        e = lambda: self.pick([v, "i", "3", "-7", "(1 << 70)", "-(1 << 65)", "0", "5"])  # noqa: E731
        ops = ["+", "-", "*", "//", "%", "&", "|", "^", "<<", ">>"]
        a = f"({e()} {self.pick(ops)} {e()})"
        return self.pick([a, f"({a} {self.pick(ops)} {e()})", f"(~{a})", f"(-{a})", f"({a} if {e()} < {e()} else {e()})",
                          f"({v} << (i % 5))", f"({v} >> (i - 2))", f"({v} // (i - 2))", f"({v} % (i - 1))",
                          f"({v} << (i * 1000))", f"(1 >> (0 - i))"])

    def istmts(self, vs, ind, d):
        p = "    " * ind
        out = []
        for _ in range(self.r.randint(1, 4)):
            k = self.r.randint(0, 15)
            v = self.pick(vs)
            if k <= 3 or d > 1:
                out.append(p + f"{v} = {self.iexpr(vs)}")
            elif k == 4:
                out.append(p + f"{v} {self.pick(['+=', '-=', '^=', '&=', '|=', '*=', '<<=', '>>=', '//=', '%=', '/='])} {self.iexpr(vs)}")
            elif k == 5:
                out += [p + f"if {self.iexpr(vs)}:"] + self.istmts(vs, ind + 1, d + 1)
                if self.r.random() < 0.6:
                    out += [p + "else:"] + self.istmts(vs, ind + 1, d + 1)
            elif k == 6:
                n = self.pick(["3", "4", "8", "0", "1", "6", "70"])
                out += [p + f"for i in range({n}):"] + self.istmts(vs + ["i"], ind + 1, d + 1)
            elif k == 7:
                out += [p + f"for i in range({self.pick(['1, ', '2, ', '0, '])}{self.pick(['n', '5', 'a'])}{self.pick(['', ', 2', ', 1', ', 0', ', -1', ', k'])}):"] + \
                    self.istmts(vs + ["i"], ind + 1, d + 1)
            elif k == 8:
                out += [p + f"for e in {self.pick(['data', 't', 'tab'])}:"] + self.istmts(vs + ["e"], ind + 1, d + 1)
            elif k == 9:
                out += [p + f"while {v} {self.pick(['<', '!=', '>'])} {self.pick(['8', 'n', '0'])}:"] + \
                    self.istmts(vs, ind + 1, d + 1) + [p + f"    {v} += 1"]
            elif k == 10:
                out.append(p + f"{self.pick(['t', 'data', 'out'])}[{self.pick(vs)}] = {self.iexpr(vs)}")
            elif k == 11:
                out.append(p + f"{self.pick(['out.append', 'imp', 'print', 'data.extend'])}({self.pick(vs)})")
            elif k == 12:
                out += [p + f"if {self.iexpr(vs)}:", p + f"    return {self.iexpr(vs)}"]
            elif k == 13:
                c = self.pick(["5", "1", "-3", "(1 << 70)"])
                out += [p + f"{v} = {c}", p + f"for i in range({self.pick(['3', '4', '6'])}):",
                        p + f"    {v} = {self.cexpr(v)}"]
            elif k == 14:
                out.append(p + self.pick(["pass", "x, y = y, x", "del t", f"{v}: int = {self.iexpr(vs)}",
                                          "a.b = 1", "with q: pass", "break" if d else "pass"]))
            else:
                out.append(p + f"{self.pick(['t', 'data'])}[{self.pick(vs)}] += {self.iexpr(vs)}")
        return out

    def ifunc(self, name, ind=0):
        p = "    " * ind
        ps = self.pick(["a, b", "a, b, n", "n", "a", "data, n", "a, b, t", "x, k", "a, *rest", "a, **kw", "a, b=1"])
        vs = [x.strip().split("=")[0].lstrip("*") for x in ps.split(",")] + ["acc", "x", "y"]
        body = ["    " + x for x in self.istmts(vs, ind, 0)]
        body.append(p + "    return " + self.iexpr(vs))
        out = [p + f"def {name}({ps}):"] + body
        if self.r.random() < 0.3:
            out = [self.respell(x) for x in out]
        return out

    def respell(self, line):
        """Some names written in another spelling with the same NFKC form,
        so a parameter and its uses differ in the source but not to CPython."""
        import re
        return re.sub(r"(?<![\w.'\"])(a|b|n|x|k|acc|data|h)(?!\w)",
                      lambda m: self.pick(RESPELL[m.group(1)]) if self.r.random() < 0.5 else m.group(1), line)

    def module(self):
        lines = []
        if self.r.random() < 0.3:
            lines.append('"""A module docstring \u00e9."""')
        for _ in range(self.r.randint(2, 5)):
            k = self.r.randint(0, 6)
            if k <= 1:
                lines += self.stmt(0, 0)
            elif k <= 4:
                lines += self.ifunc(self.pick(["h", "g", "f", "model", "step", "imp", "h"]))
            elif k == 5:
                lines += [f"class {self.pick(['C', 'Hasher'])}:"] + self.ifunc("step", 1) + \
                    ["    " + x for x in self.ifunc("h", 1)]
            else:
                outer = self.ifunc("outer")
                lines += outer[:1] + ["    " + x for x in self.ifunc("inner")] + outer[1:]
        return "\n".join(lines) + "\n"


def py_fuzz(seed, n):
    r = random.Random(seed)
    g = PyGen(r)
    files, tries = [], 0
    while len(files) < n and tries < n * 40:
        tries += 1
        text = g.module()
        try:
            ast.parse(text)
            list(tokenize.generate_tokens(io.StringIO(text).readline))
        except (SyntaxError, tokenize.TokenError, ValueError, RecursionError):
            continue
        files.append(text)
    return files, tries


def fuzz(idol, prog, seed, n):
    files, tries = py_fuzz(seed, n)
    with tempfile.TemporaryDirectory() as d:
        root = os.path.join(d, "fz")
        os.makedirs(os.path.join(root, "m"))
        for i, text in enumerate(files):
            open(os.path.join(root, "m", f"f{i:04d}.py"), "w", encoding="utf-8").write(text)
        res = stages(idol, prog, root)
    res["seed"] = seed
    res["files"] = len(files)
    res["generated"] = tries
    res["ok"] = all(res[k]["ok"] for k in ("tokens", "trees", "rows"))
    return res


def main():
    idol, prog, lib, outp = sys.argv[1:5]
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 20261226
    res = {"corpus": stages(idol, prog, lib)}
    res["corpus"]["ok"] = all(res["corpus"][k]["ok"] for k in ("tokens", "trees", "rows"))
    res["fuzz"] = fuzz(idol, prog, seed, 200)
    res["tables"] = check_tables(os.path.join(HERE, "pyfront_main.id"))
    res["ok"] = res["corpus"]["ok"] and res["fuzz"]["ok"] and res["tables"]["ok"]
    json.dump(res, open(outp, "w"), indent=1, ensure_ascii=False)
    c, f = res["corpus"], res["fuzz"]
    print(f"pyfront: tokens {c['tokens']['identical']}/{c['tokens']['files']} ({c['tokens']['items']}), "
          f"trees {c['trees']['identical']}/{c['trees']['files']}, functions {c['rows']['functions_identical']}/"
          f"{c['rows']['functions_python']}, components {c['rows']['components_identical']}/{c['rows']['components_python']}; "
          f"fuzz seed {seed}: {f['files']} files, tokens {f['tokens']['identical']}, trees {f['trees']['identical']}, "
          f"functions {f['rows']['functions_identical']}/{f['rows']['functions_python']}, components "
          f"{f['rows']['components_identical']}/{f['rows']['components_python']}; "
          f"{'ok' if res['ok'] else 'FAIL'}")
    sys.exit(0 if res["ok"] else 1)


if __name__ == "__main__":
    main()
