"""The Idol-language front end's parse, as exact/units.py does it, written
out for clear/idolfront_main.id to be checked against.

For every .id file under the idol-lib root (walked as collect_idol walks
it), every definition idol_defs finds and iblock parses becomes one line

    D <tab> rel:name <tab> params, comma separated <tab> statements

with the statements printed as clear/replay.id's show prints a term: a
node with children as (head child ...), a node with none as its head
alone. A statement list is (list s ...), so an empty one is `list`, and a
stop is `stop`.

It also writes the files themselves, framed for the Idol program: for
each file a byte 1, its path relative to the root's parent, a newline,
then its text as Python reads it (utf-8, undecodable bytes replaced).

usage: python3 clear/idolfront_ref.py IDOL_LIB OUT.txt FILES.bin
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "exact"))
from units import iblock, idol_defs  # noqa: E402


def show(t):
    if isinstance(t, str):
        return t
    if isinstance(t, list):
        return "(list" + "".join(" " + show(x) for x in t) + ")" if t else "list"
    if len(t) == 1:
        return "{}" if t[0] == "newtable" else t[0]
    return "(" + t[0] + "".join(" " + show(x) for x in t[1:]) + ")"


def main():
    root, out_p, files_p = sys.argv[1:4]
    out, frames = [], []
    for d, ds, fs in os.walk(root):
        ds[:] = sorted(x for x in ds if not x.startswith("."))
        for fn in sorted(fs):
            if not fn.endswith(".id"):
                continue
            text = open(os.path.join(d, fn), encoding="utf-8", errors="replace").read()
            rel = os.path.relpath(os.path.join(d, fn), os.path.dirname(root))
            frames.append("\x01" + rel + "\n" + text)
            for name, params, lines in idol_defs(text):
                if not lines:
                    continue
                stmts, _ = iblock(lines, 0, lines[0][0])
                out.append(f"D\t{rel}:{name}\t{','.join(params)}\t{show(stmts)}")
    open(out_p, "w").write("\n".join(out) + "\n")
    open(files_p, "w", encoding="utf-8").write("".join(frames))
    print(len(frames), "files", len(out), "definitions")


if __name__ == "__main__":
    main()
