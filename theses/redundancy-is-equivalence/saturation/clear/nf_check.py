"""Compare clear/nf.id's verdicts with exact/nf.py's, pair by pair.

The pairs are gathered from the results directory into one input in the
shape of results/synth/synth.json: every recorded synthesis step (from,
to); every sealed store rewrite and every sealed rewrite of the rules run
(before, after); every proved compiler miss on real code; and every pair
the loop matcher left undecided. clear/nf.id then also pairs each one's
source with the next one's target. exact/nf.py's verdict is E when both terms get the same
key, D when both get keys that differ, U when either gets none. The Idol
verdict must equal it on every pair where both decide; a pair one side
decides and the other does not is counted, and an E against a D is a
failure.

    python3 clear/nf_check.py IDOL RESULTS_DIR OUT.json
"""
import json
import os
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "exact"))
from bv import parse  # noqa: E402
from nf import nfkey  # noqa: E402

# exact/nf.py's own default depth; a form that needs more memory than this
# is a MemoryError, which nfkey turns into no key (undecided), as it would
# in the run that made the results
resource_cap = 5 << 30


def gather(d):
    src = {}
    S = json.load(open(os.path.join(d, "synth", "synth.json")))
    src["synthesis steps"] = [(s["from"], s["to"]) for rw in S["rewrites"] for s in rw["steps"]]
    src["sealed store rewrites"] = [(r["before"], r["after"]) for r in
                                    json.load(open(os.path.join(d, "store", "store_sealed.json")))["rewrites"]]
    src["sealed rules rewrites"] = [(r["before"], r["after"]) for r in
                                    json.load(open(os.path.join(d, "rules", "rules.json")))["sealed_rewrites"]]
    src["compiler misses on real code"] = [(m["before"], m["after"]) for m in
                                           json.load(open(os.path.join(d, "corpus", "corpus.json")))["misses"]]
    src["loop pairs left undecided"] = [tuple(json.loads(x)) for x in
                                        open(os.path.join(d, "loops", "loops_undecided.jsonl")) if x.strip()]
    return src


def main(idol, d, out_p):
    src = gather(d)
    steps = [p for v in src.values() for p in v]
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        json.dump({"rewrites": [{"steps": [{"from": a, "to": b} for a, b in steps]}]}, f)
        inp = f.name
    t0 = time.perf_counter()
    with open(inp, "rb") as fh:
        r = subprocess.run([idol, "run", os.path.join(HERE, "nf.id")], stdin=fh, capture_output=True)
    idol_s = time.perf_counter() - t0
    os.unlink(inp)
    lines = r.stdout.decode().splitlines()
    got = lines[0] if lines else ""
    summary = lines[1] if len(lines) > 1 else ""
    import resource  # after the Idol run: its runtime reserves more address space
    resource.setrlimit(resource.RLIMIT_AS, (resource_cap, resource_cap))
    n = len(steps)
    t1 = time.perf_counter()
    keys = {}

    def key(t):
        if t not in keys:
            keys[t] = nfkey(parse(t))
        return keys[t]

    want = []
    for i in range(2 * n):
        a = steps[i % n][0]
        b = steps[i % n][1] if i < n else steps[(i + 1) % n][1]
        ka, kb = key(a), key(b)
        want.append("U" if ka is None or kb is None else ("E" if ka == kb else "D"))
    py_s = time.perf_counter() - t1
    same = sum(1 for x, y in zip(got, want) if x == y)
    conflict = sum(1 for x, y in zip(got, want) if {x, y} == {"E", "D"})
    idol_only = sum(1 for x, y in zip(got, want) if y == "U" and x != "U")
    py_only = sum(1 for x, y in zip(got, want) if x == "U" and y != "U")
    idol_eq_py_undecided = sum(1 for x, y in zip(got, want) if x == "E" and y == "U")
    # an equal form Python could not reach counts only on a recorded pair
    # already proved another way (a replayed certificate, the solver or the
    # normal form in the run that recorded it); the loop matcher's pairs and
    # every shifted pair are not proved, so an E there would fail the check
    proved = {"synthesis steps", "sealed store rewrites", "sealed rules rewrites", "compiler misses on real code"}
    lo, owner = 0, []
    for k, v in src.items():
        owner += [k] * len(v)
        lo += len(v)
    unproved_eq = [i for i, (x, y) in enumerate(zip(got, want))
                   if x == "E" and y == "U" and (i >= n or owner[i] not in proved)]
    res = {"pairs": 2 * n, "sources": {k: len(v) for k, v in src.items()},
           "idol_exit": r.returncode, "idol_summary": summary,
           "idol": {"equal": got.count("E"), "different": got.count("D"), "undecided": got.count("U")},
           "python": {"equal": want.count("E"), "different": want.count("D"), "undecided": want.count("U")},
           "same_verdict": same, "equal_vs_different_conflicts": conflict,
           "decided_by_idol_only": idol_only, "equal_by_idol_only": idol_eq_py_undecided,
           "equal_by_idol_only_on_unproved_pairs": len(unproved_eq),
           "decided_by_python_only": py_only,
           "idol_seconds": round(idol_s, 2), "python_seconds": round(py_s, 2),
           "first_mismatches": [i for i, (x, y) in enumerate(zip(got, want)) if x != y][:20]}
    # where both decide they agree; where only Idol decides, a D proves
    # nothing and an E must be on a pair proved another way
    res["ok"] = (r.returncode == 0 and len(got) == 2 * n and conflict == 0
                 and same + idol_only + py_only == 2 * n and not unproved_eq)
    json.dump(res, open(out_p, "w"), indent=1)
    print(json.dumps(res, indent=1))
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:4]))
