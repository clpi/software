"""Check clear/idolunits_main.id, the Idol-language front end's symbolic
execution written in Idol, against exact/units.py.

Both read every .id file under the pinned idol-lib. units.py runs
collect_idol (parse, inline, run, loops, unrolling, schedules, qualified
calls), then readvars and collect_all's size filters on each unit; the
Idol program does the same steps and prints its components. Every
component must come out the same: the same site and the same term,
character for character, including the crc32 names of qualified calls
and read inputs and the ids units.py gives loops. Between the two
both run the constant-table pass of exact/tables.py on the Idol units: a
concrete interpreter gives every top-level table of a file, a unit term
of one input that reproduces a whole table at every index is its
generator, and a read the range analysis places inside the table becomes
that term. The tables, generators and reads rewritten must agree too.

Two more checks:

1. The Idol half of results/clear/comps.json (the components the rest
   of CLEAR reads: every one with a term, not a bare name) must be
   exactly the Idol program's output. comps.json was written by
   collect_all with the C units in the table pass's candidate pool too;
   the rows agreeing shows no C unit changed an Idol component.
2. A fuzz: 300 random files of the shapes the front end treats apart
   (pure and impure helpers, ifs that return part way, loops a constant
   decides, loops over data, fill and ring loops, nested loops, bit
   selects, tables with and without a generator, reads inside and
   outside a table's range, a top-level call that fails, one that runs
   out of the interpreter's budget) go through both, which must agree
   component for component, loop id for loop id.

The concrete interpreter's calls nest at most 2 deep on the corpus and 1
in the fuzz; Python would raise RecursionError near 1,000 frames, where
the Idol interpreter stops at 200 calls and counts it (toodeep, which
must be 0).

usage: idolunits_check.py IDOL UNITS.id IDOL_LIB OUT.json [SEED]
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
import units  # noqa: E402
import tables  # noqa: E402


def frames(root):
    out = []
    for d, ds, fs in os.walk(root):
        ds[:] = sorted(x for x in ds if not x.startswith("."))
        for fn in sorted(fs):
            if fn.endswith(".id"):
                text = open(os.path.join(d, fn), encoding="utf-8", errors="replace").read()
                rel = os.path.relpath(os.path.join(d, fn), os.path.dirname(root))
                out.append("\x01" + rel + "\n" + text)
    return "".join(out)


def python_rows(root):
    t0 = time.time()
    out = []
    units.collect_idol(root, out)
    log = []
    tables.apply_tables(out, root, log)
    rows = {}
    for u in out:
        units.readvars(u)
        for k, t in u.comps.items():
            if units.dsize(t, set()) <= 400 and units.tsize(t, {}) <= units.TREE \
                    and (u.kind == "loop" or not isinstance(t, str)):
                rows[f"idol {u.site}:{k}"] = units.sexpr(t)
    return rows, time.time() - t0, next(units._LOOPIDS), log


# ------------------------------------------------------------ fuzz
# Random files of the shapes the front end treats specially: pure helpers
# (inlined), helpers with stores (effects), ifs that return part way,
# loops a constant decides (unrolled), loops over data (loop atoms),
# loops that fill or ring an array (schedules), nested loops, tables,
# bit selects, method calls, and top-level tables built by a function
# (the table pass, with reads inside and outside the table's range).
VARS = ["a", "b", "n", "x", "c", "s"]
ARRS = ["t", "w", "tab", "buf"]


def fexpr(r, d, funcs):
    c = r.random()
    if d > 2 or c < 0.25:
        k = r.random()
        if k < 0.55:
            return r.choice(VARS)
        if k < 0.8:
            return str(r.choice([0, 1, 2, 3, 7, 8, 15, 16, 255, 256, 3988292384]))
        return r.choice(["0xFF", "0xEDB88320", "4294967295", "true", "false", "64"])
    if c < 0.55:
        op = r.choice(["+", "-", "*", "//", "%", "&", "|", "~", "<<", ">>", "<", "<=", ">", ">=",
                       "==", "!=", "and", "or", "&", "+"])
        return f"({fexpr(r, d + 1, funcs)} {op} {fexpr(r, d + 1, funcs)})"
    if c < 0.62:
        return f"{r.choice(['-', '~', 'not '])}{fexpr(r, d + 1, funcs)}"
    if c < 0.75:
        return f"{r.choice(ARRS)}[{fexpr(r, d + 1, funcs)}]"
    if c < 0.85 and funcs:
        name, np = r.choice(funcs)
        return f"{name}(" + ", ".join(fexpr(r, d + 1, funcs) for _ in range(np)) + ")"
    if c < 0.9:
        return f"{r.choice(VARS)}:len()"
    if c < 0.95:
        return f"({fexpr(r, d + 1, funcs)} ^ {r.choice(['2', '3', 'n'])})"
    # a bit select: x = x ~ (k & -(c))
    v = r.choice(VARS)
    return f"({v} ~ (3988292384 & -(({v} & 1) == 1)))"


def fblock(r, ind, depth, funcs, out, ctr):
    pad = " " * ind
    for _ in range(r.randint(1, 4)):
        c = r.random()
        if depth < 3 and c < 0.12:
            k = f"k{ctr[0]}"
            ctr[0] += 1
            out.append(f"{pad}{k} = {r.choice([0, 1])}")
            out.append(f"{pad}while {k} < {r.choice([1, 2, 4, 8, 9])}")
            fblock(r, ind + 4, depth + 1, funcs, out, ctr)
            out.append(f"{pad}    {k} = {k} + 1")
        elif depth < 3 and c < 0.2:
            out.append(f"{pad}i = 0")
            out.append(f"{pad}while i < n")
            fblock(r, ind + 4, depth + 1, funcs, out, ctr)
            out.append(f"{pad}    i = i + 1")
        elif depth < 3 and c < 0.26:
            a = r.choice(ARRS)
            j = f"j{ctr[0]}"
            ctr[0] += 1
            out.append(f"{pad}{j} = {r.choice([0, 1])}")
            out.append(f"{pad}while {j} < {r.choice([8, 16, 20])}")
            if r.random() < 0.5:
                out.append(f"{pad}    {a}[{j} + 1] = {a}[{j}] + {a}[{j} - 1] * {fexpr(r, 2, funcs)}")
            else:
                out.append(f"{pad}    if {j} >= 4")
                out.append(f"{pad}        {a}[{j} % 4] = {a}[({j} - 1) % 4] ~ {a}[({j} - 4) % 4]")
            out.append(f"{pad}    {j} = {j} + 1")
        elif depth < 3 and c < 0.32:
            out.append(f"{pad}for {r.choice(['p', 'q'])} = 1, {r.choice(['4', 'n', '8'])}")
            fblock(r, ind + 4, depth + 1, funcs, out, ctr)
        elif depth < 3 and c < 0.45:
            out.append(f"{pad}if {fexpr(r, 1, funcs)}")
            fblock(r, ind + 4, depth + 1, funcs, out, ctr)
            if r.random() < 0.5:
                out.append(f"{pad}else")
                fblock(r, ind + 4, depth + 1, funcs, out, ctr)
        elif c < 0.55:
            out.append(f"{pad}{r.choice(ARRS)}[{fexpr(r, 1, funcs)}] = {fexpr(r, 1, funcs)}")
        elif c < 0.6 and funcs:
            name, np = r.choice(funcs)
            out.append(f"{pad}{name}(" + ", ".join(r.choice(VARS + ARRS) for _ in range(np)) + ")")
        elif c < 0.66:
            out.append(f"{pad}return {fexpr(r, 0, funcs)}")
        elif c < 0.7:
            out.append(f"{pad}{r.choice(VARS)} = {{}}")
        else:
            out.append(f"{pad}{r.choice(VARS)} = {fexpr(r, 0, funcs)}")


def sem_fuzz(seed, n):
    r = random.Random(seed)
    files = []
    for f in range(n):
        lines, funcs = [], []
        for d in range(r.randint(2, 6)):
            np = r.randint(0, 3)
            ps = ["a", "b", "n"][:np]
            lines.append(f"g{d} = ({', '.join(p + r.choice(['', ': i64']) for p in ps)})")
            ctr = [0]
            fblock(r, 4, 0, funcs, lines, ctr)
            lines.append(f"    {fexpr(r, 0, funcs)}")
            funcs.append((f"g{d}", np))
        if r.random() < 0.6:
            g = r.choice(["((i * 3 + 1) ~ (i // 2))", "(i * i) & 255", "((i - 1) ~ ((i - 1) >> 1))",
                          "(i + 7) % 13", f"(i * {r.randint(3, 99999)}) % {r.randint(5, 999)}"])
            sz = r.choice([8, 16, 32, 4])
            base = r.choice([1, 1, 0])
            lines += ["build = ()", "    t = {}", f"    i = {base}", f"    while i <= {sz}",
                      f"        t[i] = {g}", "        i = i + 1", f"    t[0] = {sz}", "    return t"]
            lines += r.choice([["tab = build()"], ["tab = build()", "tab2 = missing(3)", "tab3 = build()"],
                               ["n0 = 5", "tab = build()", "w = {}"], ["tab = build(1)"],
                               ["tab = build()", "x = tab[1] + tab[2]", "buf = build()"]])
            if r.random() < 0.7:
                lines += ["gen = (i)", f"    {g}"]
            lines += ["look = (x)", f"    tab[(x & {sz - 1}) + 1] + tab[x + 1] + tab[(x % {sz}) + {base}]",
                      "look2 = (x)", f"    buf[(x >> 60) + 1] + tab[((x | 3) & 7) + 1] + tab[(x // 4096) - 1]"]
        if f == n - 1:
            # the interpreter's budget (3,000,000 steps) runs out on this one
            lines += ["spin = ()", "    i = 0", "    while i < 2000000", "        i = i + 1", "    i",
                      "big = spin()", "tab = build()"]
        files.append((f"fz/f{f:04d}.id", "\n".join(lines) + "\n"))
    return files


def fuzz(idol, prog, seed, n):
    files = sem_fuzz(seed, n)
    with tempfile.TemporaryDirectory() as d:
        root = os.path.join(d, "fz")
        os.makedirs(root)
        for rel, text in files:
            open(os.path.join(d, rel), "w").write(text)
        before = next(units._LOOPIDS)
        units._LOOPIDS = __import__("itertools").count()
        py, _, loops, log = python_rows(root)
        units._LOOPIDS = __import__("itertools").count(before)
        blob = "".join("\x01" + rel + "\n" + text for rel, text in files).encode()
        p = subprocess.run([idol, "run", prog], input=blob, capture_output=True)
    mine, total = {}, None
    for line in p.stdout.decode("utf-8", errors="replace").split("\n"):
        if line.startswith("U\t"):
            _, site, term = line.split("\t", 2)
            mine[site] = term
        elif line.startswith("T "):
            total = line
    same = sum(1 for s in py if mine.get(s) == py[s])
    diff = sorted(set(s for s in py if mine.get(s) != py[s]) | (set(mine) - set(py)))
    want = (f"tables {len(log)} generators {sum(1 for e in log if e.get('generator'))} "
            f"reads {sum(e.get('reads_rewritten', 0) for e in log)}")
    res = {"seed": seed, "files": n, "python_components": len(py), "idol_components": len(mine),
           "identical": same, "differ_count": len(diff), "python_loop_ids": loops, "idol_total": total,
           "python_tables": want, "idol_exit": p.returncode,
           "ok": p.returncode == 0 and same == len(py) == len(mine) and total is not None and want in total}
    if diff:
        s = diff[0]
        res["first_difference"] = {"site": s, "python": py.get(s, "")[:2000], "idol": mine.get(s, "")[:2000]}
    return res


def main():
    idol, prog, root, out_p = sys.argv[1:5]
    py, py_s, py_loops, log = python_rows(root)
    with tempfile.NamedTemporaryFile("w", suffix=".bin", delete=False, encoding="utf-8") as f:
        f.write(frames(root))
        fp = f.name
    t0 = time.time()
    p = subprocess.run([idol, "run", prog], stdin=open(fp, "rb"), capture_output=True)
    idol_s = time.time() - t0
    os.unlink(fp)
    text = p.stdout.decode("utf-8", errors="replace")
    mine, total = {}, None
    for line in text.split("\n"):
        if line.startswith("U\t"):
            _, site, term = line.split("\t", 2)
            mine[site] = term
        elif line.startswith("T "):
            total = line
    same = sum(1 for s in py if mine.get(s) == py[s])
    differ = sorted(s for s in py if s in mine and mine[s] != py[s])
    only_py = sorted(set(py) - set(mine))
    only_idol = sorted(set(mine) - set(py))
    nt = sum(1 for e in log)
    ng = sum(1 for e in log if e.get("generator"))
    nr = sum(e.get("reads_rewritten", 0) for e in log)
    want = f"tables {nt} generators {ng} reads {nr}"
    res = {
        "python_components": len(py), "idol_components": len(mine), "identical": same,
        "differ": differ[:20], "differ_count": len(differ),
        "only_python": only_py[:20], "only_python_count": len(only_py),
        "only_idol": only_idol[:20], "only_idol_count": len(only_idol),
        "python_loop_ids": py_loops, "idol_total": total, "idol_exit": p.returncode,
        "idol_stderr": p.stderr.decode("utf-8", errors="replace")[-2000:],
        "python_seconds": round(py_s, 2), "idol_seconds": round(idol_s, 2),
        "python_tables": want,
        "ok": p.returncode == 0 and same == len(py) == len(mine) and total is not None and want in total
              and total.endswith("toodeep 0"),
    }
    # the Idol half of results/clear/comps.json, the input the rest of
    # CLEAR (store, learning, completion, residual search) reads: its
    # rows are the components with a term (not a bare name)
    comps = os.path.join(HERE, "..", "results", "clear", "comps.json")
    C = {c["site"]: c["term"] for c in json.load(open(comps))["components"] if c["site"].startswith("idol ")}
    mine_terms = {s: t for s, t in mine.items() if t.startswith("(")}
    res["comps_json_idol_rows"] = len(C)
    res["comps_json_idol_rows_reproduced"] = sum(1 for s in C if mine_terms.get(s) == C[s])
    res["comps_json_idol_rows_extra"] = len(set(mine_terms) - set(C))
    res["ok"] = res["ok"] and res["comps_json_idol_rows_reproduced"] == len(C) == len(mine_terms)
    res["fuzz"] = fuzz(idol, prog, int(sys.argv[5]) if len(sys.argv) > 5 else 20261225, 300)
    res["ok"] = res["ok"] and res["fuzz"]["ok"]
    if differ:
        s = differ[0]
        res["first_difference"] = {"site": s, "python": py[s][:3000], "idol": mine[s][:3000]}
    json.dump(res, open(out_p, "w"), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k not in ("first_difference",)}, indent=1))


if __name__ == "__main__":
    main()
