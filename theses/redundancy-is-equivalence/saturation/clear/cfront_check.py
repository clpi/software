"""Check clear/cfront_main.id, the C front end written in Idol, against
exact/units.py's C front end, stage by stage, on every .c file of the
pinned idol-lib and on fuzzed C files.

1. Preprocessing: every file's tokens after the Idol preprocessor equal
   the tokens of units.preprocess (gcc -E -P with units.py's flags and
   CPRE), token for token.
2. Parsing: every file's tree from the Idol parser (pycparser's grammar
   and units.parse_c's retry typedefs) equals pycparser's, printed the
   same compact way.
3. Lowering: every C function units.collect_c runs, its statements after
   CF (C's types, promotions, conversions, masks, unsigned comparisons
   and shifts, signed division as calls) are the Idol lowering's,
   character for character.
4. Rows: the whole front end, Idol files then C files, as collect_all
   writes results/clear/comps.json: every unit run (inlining, loops,
   unrolling, qualified calls), the C constant tables and the Idol ones
   (generators found, reads rewritten), read inputs and their types, the
   size filters. Every component must come out the same, with the same
   domains, the C table log and the loop ids too, and the 1,795 rows of
   comps.json must be exactly the Idol program's output.
5. A fuzz: random C files (every integer type, suffixed, hex, octal and
   character constants up to 2^64 - 1, casts, the usual conversions,
   shifts, unsigned compares, ternaries, short-circuit operators, arrays
   and pointer stores, pure and impure helpers, loops a constant decides
   and loops over data, compound assignments and increments, constant
   tables with and without a generator, statements CF stops at, a type
   name only the retry loop declares, and #if and #elif conditions over
   signed, unsigned and character constants) go through stages 1 to 4 in
   both.

usage: cfront_check.py IDOL CFRONT.id IDOL_LIB OUT.json [SEED]
CFRONT.id is clear/replay.id's library, idolfront_main.id and
idolunits_main.id (each cut at its driver), then cfront_main.id.
"""
import itertools
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "exact"))
import units  # noqa: E402
from pycparser import c_ast as A  # noqa: E402

TOK = re.compile(r'\s*(?:([A-Za-z_]\w*)|((?:\d|\.\d)(?:[eEpP][+-]|[\w.])*)|("(?:\\.|[^"\\\n])*")|'
                 r'(\'(?:\\.|[^\'\\\n])*\')|(\.\.\.|<<=|>>=|->|\+\+|--|<<|>>|[<>=!*/%+\-&^|]=|&&|\|\||##|'
                 r'[\[\](){}.&*+\-~!/%<>^|?:;=,#]))')


def walk(root, ext, skip=()):
    for d, ds, fs in os.walk(root):
        ds[:] = sorted(x for x in ds if not x.startswith(".") and x not in skip)
        for fn in sorted(fs):
            if fn.endswith(ext):
                path = os.path.join(d, fn)
                yield path, os.path.relpath(path, os.path.dirname(root))


def frames(idol_root, c_root):
    out = []
    if idol_root:
        for path, rel in walk(idol_root, ".id"):
            text = open(path, encoding="utf-8", errors="replace").read()
            out.append(b"\x01" + rel.encode() + b"\n" + text.encode())
    for path, rel in walk(c_root, ".c", ("target", "node_modules")):
        out.append(b"\x01" + rel.encode() + b"\n" + open(path, "rb").read())
    return b"".join(out)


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


# ------------------------------------------------------------ references
def ref_tokens(c_root):
    out = {}
    for path, rel in walk(c_root, ".c", ("target", "node_modules")):
        txt = units.preprocess(path)
        toks, pos = [], 0
        while True:
            m = TOK.match(txt, pos)
            if not m:
                if txt[pos:].strip():
                    toks.append("<unlexed>")
                break
            toks.append(m.group(m.lastindex))
            pos = m.end()
        out[rel] = toks
    return out


def q(s):
    return s if s is not None else "-"


def ty(t):
    if t is None:
        return "-"
    if isinstance(t, A.TypeDecl):
        b = t.type
        if isinstance(b, A.IdentifierType):
            return f"(td (it {'.'.join(b.names)}))"
        return "(td (su))"
    if isinstance(t, A.PtrDecl):
        return f"(ptr {ty(t.type)})"
    if isinstance(t, A.ArrayDecl):
        return f"(arr {ty(t.type)})"
    if isinstance(t, A.FuncDecl):
        return f"(fn {ty(t.type)} {params(t.args)})"
    if isinstance(t, (A.Struct, A.Union, A.Enum)):
        return "(su)"
    if isinstance(t, A.IdentifierType):
        return f"(it {'.'.join(t.names)})"
    return f"(?{type(t).__name__})"


def params(pl):
    if pl is None:
        return "-"
    out = []
    for p in pl.params:
        if isinstance(p, A.Decl):
            out.append(decl(p))
        elif isinstance(p, A.Typename):
            out.append(f"(typename {ty(p.type)})")
        elif isinstance(p, A.EllipsisParam):
            out.append("ellipsis")
        elif isinstance(p, A.ID):
            out.append(f"(id {p.name})")
        else:
            out.append(f"(?{type(p).__name__})")
    return "(params" + "".join(" " + x for x in out) + ")"


def decl(d):
    c = "c" if "const" in (d.quals or []) else "-"
    return f"(decl {q(d.name)} {c} {ty(d.type)} {ex(d.init)})"


def ex(e):
    if e is None:
        return "-"
    if isinstance(e, A.ID):
        return f"(id {e.name})"
    if isinstance(e, A.Constant):
        return f"(const {e.type.replace(' ', '.')} {e.value if e.type != 'string' else 's'})"
    if isinstance(e, A.BinaryOp):
        return f"(bin {e.op} {ex(e.left)} {ex(e.right)})"
    if isinstance(e, A.UnaryOp):
        if isinstance(e.expr, A.Typename):
            return f"(un {e.op} (typename {ty(e.expr.type)}))"
        return f"(un {e.op} {ex(e.expr)})"
    if isinstance(e, A.TernaryOp):
        return f"(tern {ex(e.cond)} {ex(e.iftrue)} {ex(e.iffalse)})"
    if isinstance(e, A.Cast):
        return f"(cast {ty(e.to_type.type)} {ex(e.expr)})"
    if isinstance(e, A.FuncCall):
        return f"(call {ex(e.name)} {ex(e.args)})"
    if isinstance(e, A.ArrayRef):
        return f"(aref {ex(e.name)} {ex(e.subscript)})"
    if isinstance(e, A.StructRef):
        return f"(sref {ex(e.name)} {e.type} {ex(e.field)})"
    if isinstance(e, A.Assignment):
        return f"(assign {e.op} {ex(e.lvalue)} {ex(e.rvalue)})"
    if isinstance(e, A.ExprList):
        return "(elist" + "".join(" " + ex(x) for x in e.exprs) + ")"
    if isinstance(e, A.InitList):
        return "(init" + "".join(" " + ex(x) for x in e.exprs) + ")"
    if isinstance(e, A.NamedInitializer):
        return f"(named {ex(e.expr)})"
    if isinstance(e, A.CompoundLiteral):
        return f"(complit {ty(e.type.type)} {ex(e.init)})"
    if isinstance(e, A.Typename):
        return f"(typename {ty(e.type)})"
    return st(e)


def st(s):
    if s is None:
        return "-"
    if isinstance(s, A.Compound):
        return "(comp" + "".join(" " + st(x) for x in (s.block_items or [])) + ")"
    if isinstance(s, A.Decl):
        return decl(s)
    if isinstance(s, A.Typedef):
        return f"(typedef {s.name} {ty(s.type)})"
    if isinstance(s, A.DeclList):
        return "(decllist" + "".join(" " + st(x) for x in s.decls) + ")"
    if isinstance(s, A.If):
        return f"(if {ex(s.cond)} {st(s.iftrue)} {st(s.iffalse)})"
    if isinstance(s, A.For):
        return f"(for {st(s.init)} {ex(s.cond)} {ex(s.next)} {st(s.stmt)})"
    if isinstance(s, A.While):
        return f"(while {ex(s.cond)} {st(s.stmt)})"
    if isinstance(s, A.DoWhile):
        return f"(dowhile {ex(s.cond)} {st(s.stmt)})"
    if isinstance(s, A.Switch):
        return f"(switch {ex(s.cond)})"
    if isinstance(s, A.Case):
        return f"(case {ex(s.expr)}" + "".join(" " + st(x) for x in s.stmts) + ")"
    if isinstance(s, A.Default):
        return "(default" + "".join(" " + st(x) for x in s.stmts) + ")"
    if isinstance(s, A.Label):
        return f"(label {s.name} {st(s.stmt)})"
    if isinstance(s, A.Goto):
        return f"(goto {s.name})"
    if isinstance(s, A.Break):
        return "(break)"
    if isinstance(s, A.Continue):
        return "(continue)"
    if isinstance(s, A.Return):
        return f"(ret {ex(s.expr)})"
    if isinstance(s, A.EmptyStatement):
        return "(empty)"
    if isinstance(s, A.FuncDef):
        return f"(funcdef {decl(s.decl)} {st(s.body)})"
    if isinstance(s, (A.ID, A.Constant, A.BinaryOp, A.UnaryOp, A.TernaryOp, A.Cast, A.FuncCall,
                      A.ArrayRef, A.StructRef, A.Assignment, A.ExprList)):
        return ex(s)
    return f"(?{type(s).__name__})"


def ref_trees(c_root):
    out = {}
    for path, rel in walk(c_root, ".c", ("target", "node_modules")):
        try:
            tree, _ = units.parse_c(path)
        except Exception:
            out[rel] = ["FAIL"]
            continue
        out[rel] = [st(e) for e in tree.ext]
    return out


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


def ref_rows(idol_root, c_root):
    """collect_all (as comps.json was written, without Python files), with
    the C functions' lowered statements, the loop id the C files start at,
    and every component kept: site, term, domains (C only)."""
    emitted, start = [], []
    orig_emit, orig_c = units.emit_fn, units.collect_c

    def emit(lang, site, ps, stmts, inline, out, types):
        if lang == "c":
            emitted.append(f"{site}\t{','.join(ps)}\t{show(stmts)}")
        return orig_emit(lang, site, ps, stmts, inline, out, types)

    def collect_c(roots, out):
        n = next(units._LOOPIDS)
        units._LOOPIDS = itertools.count(n)
        start.append(n)
        return orig_c(roots, out)

    units._LOOPIDS = itertools.count()
    units.emit_fn, units.collect_c = emit, collect_c
    t0 = time.time()
    try:
        out, stats = units.collect_all(idol_root, [c_root], [])
    finally:
        units.emit_fn, units.collect_c = orig_emit, orig_c
    secs = time.time() - t0
    end = next(units._LOOPIDS)
    rows = {}
    for u in out:
        doms = " ".join(f"{k}={v}" for k, v in sorted(u.types.items()) if v != "i64")
        for k, t in u.comps.items():
            rows[f"{u.lang} {u.site}:{k}"] = (units.sexpr(t), doms if u.lang == "c" else None)
    log = [f"{e['file']}\t{e['table']}\t{e['entries']}\t{e.get('generator')}\t{e.get('reads_rewritten', 0)}"
           for e in stats["tables"] if e["file"].endswith(".c")]
    counts = (f"c_files {stats['c_files']} parsed {stats['c_parsed']} fn {stats['c_fn_units']} "
              f"loop {stats['c_loop_units']} end {end}")
    return {"S": emitted, "L": start[0] if start else end, "rows": rows, "G": log, "counts": counts,
            "seconds": round(secs, 2), "tables": stats["tables"]}


def idol_rows(text):
    S, G, rows, L, totals = [], [], {}, None, []
    for line in text.split("\n"):
        if line.startswith("S\t"):
            S.append(line[2:])
        elif line.startswith("G\t"):
            G.append(line[2:])
        elif line.startswith("L "):
            L = int(line[2:])
        elif line.startswith("U\t"):
            p = line.split("\t")
            rows[p[1]] = (p[2], p[3] if len(p) > 3 else None)
        elif line.startswith("T "):
            totals.append(line)
    return {"S": S, "G": G, "rows": rows, "L": L, "totals": totals}


def compare_rows(ref, mine):
    py, me = ref["rows"], mine["rows"]
    same = sum(1 for s in py if me.get(s) == py[s])
    differ = sorted(s for s in py if s in me and me[s] != py[s])
    res = {
        "functions_lowered_python": len(ref["S"]), "functions_lowered_idol": len(mine["S"]),
        "functions_lowered_identical": sum(1 for a, b in zip(ref["S"], mine["S"]) if a == b),
        "components_python": len(py), "components_idol": len(me), "components_identical": same,
        "components_c": sum(1 for s in py if s.startswith("c ")),
        "differ_count": len(differ), "only_python_count": len(set(py) - set(me)),
        "only_idol_count": len(set(me) - set(py)),
        "c_tables_python": ref["G"], "c_table_log_same": sorted(ref["G"]) == sorted(mine["G"]),
        "loop_id_c_starts_python": ref["L"], "loop_id_c_starts_idol": mine["L"],
        "python_counts": ref["counts"], "idol_totals": mine["totals"],
    }
    tot = " ".join(mine["totals"])

    def kv(s):
        return dict(re.findall(r"([a-z_]+) (-?\d+)", s))
    want, got = kv(ref["counts"]), kv(mine["totals"][-1] if mine["totals"] else "")
    res["counts_same"] = all(got.get(k) == v for k, v in want.items())
    res["ok"] = (res["functions_lowered_identical"] == len(ref["S"]) == len(mine["S"])
                 and same == len(py) == len(me) and res["c_table_log_same"] and ref["L"] == mine["L"]
                 and res["counts_same"] and "pperr 0 unmodelled 0" in tot and "bigentries" in tot
                 and ("toodeep 0" in tot or "toodeep" not in tot))
    bad = [i for i, (a, b) in enumerate(zip(ref["S"], mine["S"])) if a != b]
    if bad:
        res["first_lowering_difference"] = {"python": ref["S"][bad[0]][:2000], "idol": mine["S"][bad[0]][:2000]}
    d = differ or sorted(set(py) ^ set(me))
    if d:
        s = d[0]
        res["first_difference"] = {"site": s, "python": str(py.get(s))[:2000], "idol": str(me.get(s))[:2000]}
    return res


def compare_files(ref, mine, total):
    same = sum(1 for f in ref if mine.get(f) == ref[f])
    res = {"files": len(ref), "identical": same, "items": sum(len(v) for v in ref.values()), "idol_total": total,
           "ok": same == len(ref) == len(mine)}
    bad = [f for f in ref if mine.get(f) != ref[f]]
    if bad:
        a, b = ref[bad[0]], mine.get(bad[0], [])
        i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        res["first_difference"] = {"file": bad[0], "index": i, "python": a[i:i + 3], "idol": b[i:i + 3]}
    return res


# ------------------------------------------------------------ fuzz
TYPES = ["uint8_t", "uint16_t", "uint32_t", "uint64_t", "int8_t", "int16_t", "int32_t", "int64_t", "int",
         "unsigned", "unsigned int", "char", "unsigned char", "short", "unsigned short", "long", "unsigned long",
         "long long", "unsigned long long", "size_t", "word"]
CONSTS = ["0", "1", "2", "3", "5", "7", "8", "15", "16", "31", "32", "63", "255", "256", "1000", "0xFF", "0xffu",
          "0x7f", "077", "0", "1u", "3U", "1UL", "1ull", "10L", "65535", "65536", "0x7FFFFFFF", "2147483647",
          "2147483648", "0x80000000", "4294967295", "4294967295u", "4294967296", "0xEDB88320u",
          "0x9E3779B97F4A7C15ULL", "0x8000000000000000ULL", "18446744073709551615ULL", "9223372036854775807",
          "0xFFFFFFFFFFFFFFFF", "0xFFFFFFFFFFFFFFFFull", "'a'", "'0'", "' '"]
BIN = ["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", "<", ">", "<=", ">=", "==", "!=", "&&", "||",
       "+", "^", "&", ">>", "<<"]
GENS = [("(i * 3 + 1) & 255", lambda i: (i * 3 + 1) & 255),
        ("(i ^ (i >> 1))", lambda i: i ^ (i >> 1)),
        ("i * i", lambda i: i * i),
        ("(i + 7) % 13", lambda i: (i + 7) % 13),
        ("i << 2", lambda i: i << 2)]


class Gen:
    def __init__(self, r):
        self.r = r

    def const(self):
        return self.r.choice(CONSTS)

    def expr(self, sc, d=0):
        r = self.r
        c = r.random()
        if d > 2 or c < 0.3:
            if sc["vars"] and r.random() < 0.65:
                return r.choice(sc["vars"])
            return self.const()
        if c < 0.62:
            return f"({self.expr(sc, d + 1)} {r.choice(BIN)} {self.expr(sc, d + 1)})"
        if c < 0.7:
            return f"{r.choice(['-', '~', '!', '+'])}({self.expr(sc, d + 1)})"
        if c < 0.78:
            return f"({r.choice(TYPES)})({self.expr(sc, d + 1)})"
        if c < 0.83:
            return f"({self.expr(sc, d + 1)} ? {self.expr(sc, d + 1)} : {self.expr(sc, d + 1)})"
        if c < 0.92 and sc["arrs"]:
            a = r.choice(sc["arrs"])
            return f"{a}[{self.expr(sc, d + 1)}]"
        if c < 0.97 and sc["helpers"]:
            h, n = r.choice(sc["helpers"])
            return f"{h}(" + ", ".join(self.expr(sc, d + 1) for _ in range(n)) + ")"
        if sc["arrs"] and r.random() < 0.5:
            return f"*{r.choice(sc['arrs'])}"
        return f"MASK({self.expr(sc, d + 1)})"

    def block(self, sc, d, out, pad):
        r = self.r
        for _ in range(r.randint(1, 4)):
            c = r.random()
            if c < 0.14:
                t = r.choice(TYPES + ["myhash_t"] if r.random() < 0.1 else TYPES)
                v = f"v{len(sc['vars'])}"
                if r.random() < 0.8:
                    out.append(f"{pad}{t} {v} = {self.expr(sc)};")
                else:
                    out.append(f"{pad}{t} {v};")
                sc["vars"].append(v)
            elif c < 0.2:
                a = f"w{len(sc['arrs'])}"
                out.append(f"{pad}{r.choice(TYPES)} {a}[{r.choice([4, 8, 16])}]" +
                           (" = {0};" if r.random() < 0.5 else ";"))
                sc["arrs"].append(a)
            elif c < 0.38 and sc["vars"]:
                v = r.choice(sc["vars"])
                op = r.choice(["=", "=", "+=", "^=", "-=", "|=", "&=", "<<=", ">>=", "*=", "%="])
                out.append(f"{pad}{v} {op} {self.expr(sc)};")
            elif c < 0.43 and sc["vars"]:
                v = r.choice(sc["vars"])
                out.append(f"{pad}{r.choice([v + '++', '++' + v, v + '--', '--' + v])};")
            elif c < 0.5 and sc["arrs"]:
                a = r.choice(sc["arrs"])
                out.append(f"{pad}{a}[{self.expr(sc, 1)}] {r.choice(['=', '^=', '+='])} {self.expr(sc)};")
            elif c < 0.53 and sc["arrs"]:
                out.append(f"{pad}*{r.choice(sc['arrs'])} = {self.expr(sc)};")
            elif c < 0.63 and d < 2:
                out.append(f"{pad}if ({self.expr(sc, 1)}) {{")
                self.block(sc, d + 1, out, pad + "    ")
                if r.random() < 0.5:
                    out.append(f"{pad}}} else {{")
                    self.block(sc, d + 1, out, pad + "    ")
                out.append(f"{pad}}}")
            elif c < 0.72 and d < 2:
                i = f"i{d}"
                bound = r.choice(["n", "4", "8", "16", "3"])
                t = r.choice(["size_t", "int", "unsigned", "uint32_t"])
                out.append(f"{pad}for ({t} {i} = {r.choice(['0', '1'])}; {i} < {bound}; {i}++) {{")
                sc2 = dict(sc, vars=sc["vars"] + [i])
                self.block(sc2, d + 1, out, pad + "    ")
                out.append(f"{pad}}}")
            elif c < 0.77 and d < 2:
                out.append(f"{pad}while ({self.expr(sc, 1)}) {{")
                self.block(sc, d + 1, out, pad + "    ")
                out.append(f"{pad}}}")
            elif c < 0.8:
                k = r.random()
                if k < 0.3:
                    out.append(f"{pad}do {{ n = n - 1; }} while (n > 0);")
                elif k < 0.5:
                    out.append(f"{pad}switch (n) {{ case 1: n = 2; break; default: break; }}")
                elif k < 0.7 and d > 0:
                    out.append(f"{pad}{r.choice(['break;', 'continue;'])}")
                elif k < 0.85:
                    out.append(f"{pad}for (;;) {{ break; }}")
                else:
                    out.append(f"{pad}return;" if sc["void"] else f"{pad};")
            elif c < 0.86:
                args = ", ".join(r.choice(sc["vars"] + sc["arrs"] + ["0"]) for _ in range(r.randint(0, 3)))
                fn = r.choice(["printf", "memcpy", "sink", "free"])
                out.append(f"{pad}{fn}({args});" if fn != "printf" else f'{pad}printf("%d"{", " if args else ""}{args});')
            elif c < 0.9 and not sc["void"]:
                out.append(f"{pad}return {self.expr(sc)};")
            else:
                if sc["vars"]:
                    out.append(f"{pad}{r.choice(sc['vars'])} = {self.expr(sc)};")


PPCONST = ["0", "1", "2", "7", "255", "-1", "1u", "3U", "0xFFFFFFFF", "0xFFFFFFFFFFFFFFFF", "18446744073709551615",
           "9223372036854775807", "4294967296ull", "10L", "1UL", "077", "'a'", "'\\0'", "'\\xff'", "'\\377'",
           "'\\n'", "'ab'", "'\\''", "'0'", "' '", "'\\x41'", "'abcde'", "defined(MASK)", "defined NOPE", "NOPE"]


def pp_expr(r, d=0):
    """A #if condition: signed and unsigned constants, character
    constants, defined, every operator #if takes (divisors never 0,
    shift counts in 0..63)."""
    if d > 2 or r.random() < 0.3:
        return r.choice(PPCONST)
    e = lambda: pp_expr(r, d + 1)  # noqa: E731
    k = r.randint(0, 6)
    if k == 0:
        return f"({r.choice(['-', '~', '!', '+'])} {e()})"
    if k == 1:
        return f"({e()} {r.choice(['/', '%'])} {r.choice(['2', '3u', '7', '-3', '0xFFFFFFFFFFFFFFFF'])})"
    if k == 2:
        return f"({e()} {r.choice(['<<', '>>'])} {r.choice(['0', '1', '7', '31', '63'])})"
    if k == 3:
        return f"({e()} ? {e()} : {e()})"
    return f"({e()} {r.choice(['+', '-', '*', '&', '|', '^', '<', '>', '<=', '>=', '==', '!=', '&&', '||'])} {e()})"


def c_fuzz(seed, n):
    r = random.Random(seed)
    g = Gen(r)
    files = []
    for f in range(n):
        lines = ["#include <stdint.h>", "#include <stdio.h>", "#define MASK(x) ((x) & 0xFF)",
                 "typedef unsigned int word;"]
        gl = []
        if r.random() < 0.6:
            gsrc, gf = r.choice(GENS)
            sz = r.choice([8, 16, 4, 32])
            vals = [gf(i) for i in range(sz)]
            k = r.random()
            if k < 0.2:
                vals[r.randrange(sz)] += 1          # no generator fits
            elif k < 0.3:
                vals[0] = 18446744073709551615      # past an i64
            q = r.choice(["static const uint32_t", "const uint64_t", "static const int", "static uint32_t"])
            # const_init takes int and unsigned int constants only (no
            # suffix, or u): an l suffix leaves the array no table
            suffix = r.choice(["", "", "u", "U", "UL", "L"])
            lines.append(f"{q} TAB[{sz}] = {{" + ", ".join(f"{v}{suffix}" for v in vals) + "};")
            gl.append("TAB")
            if r.random() < 0.8:
                lines.append(f"static uint32_t gen(uint32_t i) {{ return {gsrc}; }}")
        # a #if a constant expression decides: which body the function
        # gets says what the condition came to
        for k in range(r.randint(0, 2)):
            lines += [f"#if {pp_expr(r)}", f"uint32_t pp{k}(uint32_t x) {{ return x + 1; }}",
                      f"#elif {pp_expr(r)}", f"uint32_t pp{k}(uint32_t x) {{ return x ^ 2; }}", "#else",
                      f"uint32_t pp{k}(uint32_t x) {{ return x * 3; }}", "#endif"]
        helpers = []
        for h in range(r.randint(0, 2)):
            np = r.randint(1, 2)
            ps = ["a", "b"][:np]
            sc = {"vars": list(ps), "arrs": list(gl), "helpers": list(helpers), "void": False}
            t = r.choice(["uint32_t", "uint64_t", "int", "uint8_t"])
            body = []
            if r.random() < 0.3:
                body.append(f"    if ({g.expr(sc, 1)}) return {g.expr(sc, 1)};")
            body.append(f"    return {g.expr(sc)};")
            lines.append(f"static {t} h{h}(" + ", ".join(f"{r.choice(TYPES)} {p}" for p in ps) + ") {")
            lines += body
            lines.append("}")
            helpers.append((f"h{h}", np))
        for k in range(r.randint(1, 3)):
            void = r.random() < 0.15
            ps = [f"{r.choice(TYPES)} x", "size_t n"]
            arrs = list(gl)
            if r.random() < 0.6:
                ps.append("const uint8_t *buf")
                arrs.append("buf")
            if r.random() < 0.3:
                ps.append("uint32_t *out")
                arrs.append("out")
            if r.random() < 0.08:
                ps.append("zz_off_t off")       # only the retry loop declares it
            sc = {"vars": ["x", "n"], "arrs": arrs, "helpers": helpers, "void": void}
            body = []
            g.block(sc, 0, body, "    ")
            if not void:
                body.append(f"    return {g.expr(sc)};")
            ret = "void" if void else r.choice(["uint32_t", "uint64_t", "int", "size_t", "uint8_t"])
            lines.append(f"{ret} f{k}({', '.join(ps)}) {{")
            lines += body
            lines.append("}")
        files.append((f"fz/f{f:04d}.c", "\n".join(lines) + "\n"))
    return files


def fuzz(idol, prog, seed, n):
    files = c_fuzz(seed, n)
    with tempfile.TemporaryDirectory() as d:
        root = os.path.join(d, "fz")
        os.makedirs(root)
        for rel, text in files:
            open(os.path.join(d, rel), "w").write(text)
        blob = frames(None, root)
        res = {"seed": seed, "files": n}
        pp, _ = run_idol(idol, prog, "pp", blob)
        mine, total = per_file(pp.stdout.decode("utf-8", errors="replace"))
        res["tokens"] = compare_files(ref_tokens(root), mine, total)
        tr, _ = run_idol(idol, prog, "ast", blob)
        mine, total = per_file(tr.stdout.decode("utf-8", errors="replace"))
        res["trees"] = compare_files(ref_trees(root), mine, total)
        ref = ref_rows(None, root)
        p, _ = run_idol(idol, prog, "rows", blob)
        res["rows"] = compare_rows(ref, idol_rows(p.stdout.decode("utf-8", errors="replace")))
        res["rows"]["files_parsed"] = ref["counts"]
        res["idol_exit"] = [pp.returncode, tr.returncode, p.returncode]
    res["ok"] = res["tokens"]["ok"] and res["trees"]["ok"] and res["rows"]["ok"] and res["idol_exit"] == [0, 0, 0]
    return res


def main():
    idol, prog, root, out_p = sys.argv[1:5]
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 20261225
    blob = frames(root, root)
    cblob = frames(None, root)
    res = {}
    t0 = time.time()
    ref_t = ref_tokens(root)
    py_pp = time.time() - t0
    p, s = run_idol(idol, prog, "pp", cblob)
    mine, total = per_file(p.stdout.decode("utf-8", errors="replace"))
    res["tokens"] = dict(compare_files(ref_t, mine, total), python_seconds=round(py_pp, 2), idol_seconds=round(s, 2),
                         idol_exit=p.returncode)
    t0 = time.time()
    ref_a = ref_trees(root)
    py_ast = time.time() - t0
    p, s = run_idol(idol, prog, "ast", cblob)
    mine, total = per_file(p.stdout.decode("utf-8", errors="replace"))
    res["trees"] = dict(compare_files(ref_a, mine, total), python_seconds=round(py_ast, 2), idol_seconds=round(s, 2),
                        idol_exit=p.returncode)
    ref = ref_rows(root, root)
    p, s = run_idol(idol, prog, "rows", blob)
    mine = idol_rows(p.stdout.decode("utf-8", errors="replace"))
    res["rows"] = dict(compare_rows(ref, mine), python_seconds=ref["seconds"], idol_seconds=round(s, 2),
                       idol_exit=p.returncode, idol_stderr=p.stderr.decode("utf-8", errors="replace")[-2000:])
    # results/clear/comps.json, the input the rest of CLEAR reads: every
    # component with a term (not a bare name), C ones with their domains
    C = {c["site"]: (c["term"], " ".join(f"{k}={v}" for k, v in c["doms"].items()) if c["site"].startswith("c ")
                     else None) for c in json.load(open(os.path.join(HERE, "..", "results", "clear", "comps.json")))
         ["components"]}
    terms = {k: v for k, v in mine["rows"].items() if v[0].startswith("(")}
    res["comps_json"] = {"rows": len(C), "c_rows": sum(1 for k in C if k.startswith("c ")),
                         "reproduced": sum(1 for k in C if terms.get(k) == C[k]),
                         "extra": len(set(terms) - set(C))}
    res["comps_json"]["ok"] = res["comps_json"]["reproduced"] == len(C) == len(terms)
    res["fuzz"] = fuzz(idol, prog, seed, 200)
    res["ok"] = all(res[k]["ok"] for k in ("tokens", "trees", "rows", "comps_json", "fuzz")) \
        and all(res[k]["idol_exit"] == 0 for k in ("tokens", "trees", "rows"))
    json.dump(res, open(out_p, "w"), indent=1)
    print(json.dumps({k: (v if k != "fuzz" else {kk: vv for kk, vv in v.items()}) for k, v in res.items()}, indent=1)[:6000])


if __name__ == "__main__":
    main()
