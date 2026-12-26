"""Reference output of exact/units.py's C front end, for clear/cfront_main.id.

Runs collect_all on the pinned idol-lib (Idol definitions, then every .c
file, as results/clear/comps.json was written) and prints:

  L n            the loop counter when the C front end starts (Idol's
                 units take the ids before it)
  S site  params  statements
                 every C function the front end runs, its statements
                 after the C lowering (CF), in the printer below
  U site:comp  term  doms
                 every C component kept, its term, and its variable
                 domains other than i64 (as comps.json writes them)
  G file table entries generator
                 the constant-table pass's log for C tables

usage: cfront_ref.py IDOL_LIB > OUT
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "exact"))
import units  # noqa: E402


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


def main():
    root = sys.argv[1]
    emitted = []
    orig_emit, orig_c = units.emit_fn, units.collect_c

    def emit(lang, site, params, st, inline, out, types):
        if lang == "c":
            emitted.append((site, params, st))
        return orig_emit(lang, site, params, st, inline, out, types)

    start = []

    def collect_c(roots, out):
        start.append(units._LOOPIDS.__reduce__()[1][0])
        return orig_c(roots, out)

    units.emit_fn, units.collect_c = emit, collect_c
    out, stats = units.collect_all(root, [root], [])
    print("L", start[0])
    for site, params, st in emitted:
        print("S", site, ",".join(params), show(st), sep="\t")
    rows = {}
    for u in out:
        if u.lang != "c":
            continue
        doms = " ".join(f"{k}={v}" for k, v in sorted(u.types.items()) if v != "i64")
        for k, t in u.comps.items():
            if not isinstance(t, str):
                rows[f"{u.site}:{k}"] = (units.sexpr(t), doms)
    for k in sorted(rows):
        print("U", k, rows[k][0], rows[k][1], sep="\t")
    for e in stats["tables"]:
        if e["file"].endswith(".c"):
            print("G", e["file"], e["table"], e["entries"], e.get("generator"), e.get("reads_rewritten", 0), sep="\t")
    print("T c_files", stats["c_files"], "parsed", stats["c_parsed"], "fn", stats["c_fn_units"],
          "loop", stats["c_loop_units"], "end", units._LOOPIDS.__reduce__()[1][0])


if __name__ == "__main__":
    main()
