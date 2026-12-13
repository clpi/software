"""Standing controls for the three pull 10 review defects.

Kept: an appended rule displaces an old derivation in a cold search; the
saved collection, its frontier and its stats must still hold the old route.
Blocks: a function ends at the next function label, not its first return,
and an empty body is no measurement. Wraps: a full width identity in the
timing harness runs clean under the undefined behaviour sanitizer.

    python3 controls.py      # one PASS or FAIL line per control
"""

import copy
import io
import json
import os
import subprocess
import sys
import tempfile
import types
from contextlib import redirect_stdout

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
try:
    import z3  # noqa: F401
except ModuleNotFoundError:
    # These fixtures never call the solver; the stub only lets the modules
    # under test import on a host without it.
    sys.modules["z3"] = types.ModuleType("z3")
import corpus_cc  # noqa: E402
import routes  # noqa: E402


def kept():
    old = {"kind": "derivation", "method": "old", "target": "y", "cycles": 5,
           "steps": 1, "rules": 1, "check_ms": 0.0, "bytes": 1, "trust": 0,
           "certificate": [["old"]], "rule_ids": [0]}
    new = {"kind": "derivation", "method": "new", "target": "z", "cycles": 1,
           "steps": 1, "rules": 1, "check_ms": 0.0, "bytes": 99, "trust": 0,
           "certificate": [["new"]], "rule_ids": [1]}

    def search(eqs, rules, strats, active=None, seen=None):
        if active is not None:
            for k in eqs:
                seen[k] = {"op"}
            return {k: [copy.deepcopy(old)] for k in eqs}
        return {k: [copy.deepcopy(new)] for k in eqs}

    saved = {n: getattr(routes, n) for n in
             ("load_rules", "strategies", "search", "whole_routes", "head", "parse")}
    routes.load_rules = lambda p: [{"round": 1, "id": 0}, {"round": 9, "id": 1}]
    routes.strategies = lambda n: []
    routes.search = search
    routes.whole_routes = lambda *a: []
    routes.head = lambda r: "op"
    routes.parse = lambda s: s
    try:
        with tempfile.TemporaryDirectory() as d:
            os.makedirs(os.path.join(d, "store"))
            with open(os.path.join(d, "store", "store_sealed.json"), "w") as f:
                json.dump({"rewrites": [{"site": "k", "before": "x"}]}, f)
            out = os.path.join(d, "out.json")
            with redirect_stdout(io.StringIO()):
                code = routes.main(d, out)
            got = json.load(open(out))
    finally:
        for n, v in saved.items():
            setattr(routes, n, v)
    held = sorted(r["method"] for r in got["routes"]["k"])
    stats = got["stats"]
    ok = (code == 0 and held == ["new", "old"] and stats["routes"] == 2
          and stats["frontier_routes"] == 2)
    return ok, f"exit {code}, saved {held}, routes {stats['routes']}, frontier {stats['frontier_routes']}"


def blocks():
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "f.s")
        with open(p, "w") as f:
            f.write("f:\n\tmov\n\tret\n.L1:\n\tadd\n\tret\ng:\n\txor\n\tret\n")
        got = corpus_cc.asm_bodies(p)
    empty = corpus_cc.mca([])
    want = {"f": ["mov", "add"], "g": ["xor"]}
    return got == want and empty is None, f"bodies {got}, empty {empty!r}"


def wraps():
    real = subprocess.run

    def run(cmd, **kw):
        # gcc carries the sanitizer (some hosts lack the clang runtime);
        # clang still runs plain and its sums must agree too
        if cmd[0] == "gcc":
            cmd = cmd + ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
        return real(cmd, **kw)

    subprocess.run = run
    try:
        miss = {"params": "int64_t x", "c_before": "x", "c_after": "x"}
        got = corpus_cc.bench([miss])
    except subprocess.CalledProcessError as e:
        text = (e.stderr or "") if isinstance(e.stderr, str) else ""
        line = text.strip().split("\n")[0][:160] if text.strip() else "no diagnostic captured"
        return False, f"exit {e.returncode}: {line}"
    finally:
        subprocess.run = real
    ok = all(got[c]["sums_agree"] == 1 and got[c]["of"] == 1 for c in ("gcc", "clang"))
    return ok, f"sums {[(c, got[c]['sums_agree'], got[c]['of']) for c in ('gcc', 'clang')]}"


if __name__ == "__main__":
    ok = True
    for t in (kept, blocks, wraps):
        try:
            p, det = t()
        except Exception as e:
            p, det = False, f"{type(e).__name__}: {e}"
        ok &= p
        print("PASS" if p else "FAIL", t.__name__, "|", det)
    sys.exit(0 if ok else 1)
