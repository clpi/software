"""Check clear/idolfront_main.id, the Idol-language front end written in
Idol, against exact/units.py.

1. The corpus: every .id file under the pinned idol-lib (384 files), as
   clear/idolfront_ref.py writes them: every definition's parameters and
   statements must come out the same, definition for definition.
2. A fuzz: random definitions built from the corner cases of the grammar
   (hex and zero-padded numbers, dotted names, method calls, keywords,
   powers, comments and strings that stop a line, odd brackets and
   equals signs, for headers with two or three parts, else branches,
   indentation that jumps) go through both parsers, which must agree on
   every one.

usage: idolfront_check.py IDOL FRONT.id IDOL_LIB OUT.json [SEED]
"""
import json
import os
import random
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "exact"))
from units import iblock, idol_defs  # noqa: E402
from idolfront_ref import show  # noqa: E402

NAMES = ["a", "b", "x", "i", "n", "t", "s", "acc", "k2", "_t", "a.b", "s.len", "and", "nil", "not", "if"]
NUMS = ["0", "7", "007", "64", "65", "0x1F", "0xff", "0X1F", "4294967295", "18446744073709551615", "1e5"]
OPS = ["+", "-", "*", "//", "%", "|", "~", "&", "<<", ">>", "..", "<", ">", "<=", ">=", "==", "!=",
       "and", "or", "^", "/", "=", "!"]


def atom(r):
    c = r.random()
    if c < 0.35:
        return r.choice(NAMES)
    if c < 0.6:
        return r.choice(NUMS)
    if c < 0.65:
        return r.choice(["true", "false", '"s"', "'c'", "x # note", "{}"])
    return None


def expr(r, d=0):
    a = atom(r) if d > 2 or r.random() < 0.3 else None
    if a is not None:
        return a
    c = r.random()
    if c < 0.45:
        return f"{expr(r, d + 1)} {r.choice(OPS)} {expr(r, d + 1)}"
    if c < 0.55:
        return f"{r.choice(['-', '~', 'not ', '- -'])}{expr(r, d + 1)}"
    if c < 0.65:
        return f"({expr(r, d + 1)})"
    if c < 0.75:
        return f"{r.choice(NAMES)}[{expr(r, d + 1)}]"
    if c < 0.85:
        n = r.randint(0, 3)
        return f"{r.choice(NAMES)}(" + ", ".join(expr(r, d + 1) for _ in range(n)) + r.choice([")", ",)", ""]) + ""
    if c < 0.92:
        return f"{r.choice(NAMES)}:{r.choice(['len', 'sub', 'byte'])}(" + ", ".join(
            expr(r, d + 1) for _ in range(r.randint(0, 2))) + ")"
    return f"{expr(r, d + 1)} ^ {r.choice(['0', '1', '3', '64', '65', 'n', '-1'])}"


def stmt(r):
    c = r.random()
    e = expr(r)
    if c < 0.3:
        return f"{r.choice(NAMES)} = {e}"
    if c < 0.4:
        return f"{r.choice(NAMES)}[{expr(r)}] = {e}"
    if c < 0.45:
        return r.choice([f"t = {{}}", "t = { }", "a == b", "a = = b", "a =  =b", "a[1] = b] = c",
                         "a [i] = 3", "x=", "return", "return  ", "returnx = 1", "else", "elif x",
                         "while(x)", "for i = 1", "for i == 1, 2", "for 1 = 1, 2"])
    if c < 0.55:
        return f"return {e}"
    return e


def block(r, ind, depth, out):
    for _ in range(r.randint(1, 4)):
        c = r.random()
        pad = " " * ind
        if depth < 3 and c < 0.15:
            out.append(f"{pad}while {expr(r)}")
            block(r, ind + r.choice([2, 2, 4, 1]), depth + 1, out)
        elif depth < 3 and c < 0.28:
            parts = [expr(r) for _ in range(r.choice([1, 2, 2, 3, 3, 4]))]
            out.append(f"{pad}for {r.choice(['i', 'j', 'k1'])} = " + ", ".join(parts))
            block(r, ind + 2, depth + 1, out)
        elif depth < 3 and c < 0.42:
            out.append(f"{pad}if {expr(r)}")
            block(r, ind + 2, depth + 1, out)
            if r.random() < 0.5:
                out.append(f"{pad}else")
                block(r, ind + r.choice([2, 2, 3]), depth + 1, out)
        elif c < 0.45:
            out.append(pad + "   " + stmt(r))   # an indent that jumps
        elif c < 0.5:
            out.append(pad + "# a comment")
        else:
            out.append(pad + stmt(r))


def fuzz_files(seed, n):
    r = random.Random(seed)
    files = []
    for f in range(n):
        lines = []
        for d in range(r.randint(1, 5)):
            ps = ", ".join(r.choice(["a", "b: i64", "s", " x : str", ""]) for _ in range(r.randint(0, 3)))
            lines.append(f"f{d} = ({ps})" + r.choice(["", "  "]))
            block(r, r.choice([2, 4]), 0, lines)
            if r.random() < 0.2:
                lines.append("top = 1")
        files.append((f"fuzz/f{f:04d}.id", "\n".join(lines) + "\n"))
    return files


def ref(files):
    out = []
    for rel, text in files:
        for name, params, lines in idol_defs(text):
            if lines:
                stmts, _ = iblock(lines, 0, lines[0][0])
                out.append(f"D\t{rel}:{name}\t{','.join(params)}\t{show(stmts)}")
    return out


def run_idol(idol, prog, files):
    blob = "".join("\x01" + rel + "\n" + text for rel, text in files).encode()
    t0 = time.time()
    p = subprocess.run([idol, "run", prog], input=blob, capture_output=True)
    lines = [ln for ln in p.stdout.decode().splitlines() if ln.startswith("D\t")]
    return p.returncode, lines, round(time.time() - t0, 2)


def compare(a, b):
    same = sum(1 for x, y in zip(a, b) if x == y)
    diff = [[x, y] for x, y in zip(a, b) if x != y][:5]
    return {"python": len(a), "idol": len(b), "same": same, "differing": diff}


def main():
    idol, prog, lib, out_p = sys.argv[1:5]
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 20261225
    files = []
    for d, ds, fs in os.walk(lib):
        ds[:] = sorted(x for x in ds if not x.startswith("."))
        for fn in sorted(fs):
            if fn.endswith(".id"):
                p = os.path.join(d, fn)
                files.append((os.path.relpath(p, os.path.dirname(lib)),
                              open(p, encoding="utf-8", errors="replace").read()))
    t0 = time.time()
    a = ref(files)
    py_s = round(time.time() - t0, 2)
    code, b, idol_s = run_idol(idol, prog, files)
    out = {"corpus": {"files": len(files), **compare(a, b), "idol_exit": code,
                      "python_seconds": py_s, "idol_seconds": idol_s}}
    ff = fuzz_files(seed, 400)
    fa = ref(ff)
    fcode, fb, _ = run_idol(idol, prog, ff)
    stops = sum(x.count("stop") for x in fa)
    out["fuzz"] = {"seed": seed, "files": len(ff), **compare(fa, fb), "idol_exit": fcode,
                   "stops_in_python": stops}
    c, f = out["corpus"], out["fuzz"]
    out["ok"] = (c["idol_exit"] == 0 and f["idol_exit"] == 0 and c["python"] == c["idol"] == c["same"] > 0
                 and f["python"] == f["idol"] == f["same"] > 0)
    json.dump(out, open(out_p, "w"), indent=1)
    print(json.dumps(out, indent=1))
    sys.exit(0 if out["ok"] else 1)


if __name__ == "__main__":
    main()
