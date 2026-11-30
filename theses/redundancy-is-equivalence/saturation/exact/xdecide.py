"""The composed exact decider, at the finest grain.

Stages, cheapest first, each one sound:
  1. identity: both sides hash-cons to one node (wsat --engine decide)
  2. refutation on the resolved points (64 per row, wsat decide)
  3. refutation on the witness ledger: every counterexample learned so
     far, appended and never removed
  4. exact normal form (nf.py): equal keys are equal functions
  5. exact decision over every 64-bit input and every callee (Z3,
     bit-vectors with uninterpreted functions); a counterexample it
     finds is appended to the ledger, so later rows refute at stage 3
Verdicts: equal (joined), differ (refuted), unknown (solver timeout).

Usage: python3 xdecide.py WSAT OBLIGATIONS.tsv [TIMEOUT_MS] > rows.jsonl
"""

import json
import zlib
import resource
import subprocess
import sys
import time

sys.path.insert(0, __file__.rsplit("/", 1)[0] or ".")
from nf import nfkey  # noqa: E402
from sem import parse  # noqa: E402

from sem import ev, mix, wrap, M64, Missing  # noqa: E402,F401


def main():
    wsat, obl = sys.argv[1], sys.argv[2]
    tmo = int(sys.argv[3]) if len(sys.argv) > 3 else 10000
    t0 = time.perf_counter()
    pre = {}
    vm = 0
    with open(obl) as f:
        p = subprocess.Popen([wsat, "--engine", "decide"], stdin=f, stdout=subprocess.PIPE, text=True)
        for l in p.stdout:
            r = json.loads(l)
            if r.get("summary"):
                vm = r["vmhwm_kb"]
            else:
                pre[r["id"]] = (r["status"], r["evals"], r["enodes"])
        p.wait()
    ledger = []  # learned counterexamples (variable assignments), append only
    out = []
    for line in open(obl):
        if not line.strip():
            continue
        rid, suite, a, b = line.rstrip("\n").split("\t")
        status, evals, enodes = pre[rid]
        rec = {"id": rid, "suite": suite, "evals": evals, "solver_s": 0.0, "ledger_evals": 0}
        if status == "refuted":
            rec.update(verdict="differ", stage="points")
            out.append(rec)
            continue
        if enodes and a == b:
            rec.update(verdict="equal", stage="identity")
            out.append(rec)
            continue
        ta, tb = parse(a), parse(b)
        hit = False
        cnt = [0]
        for env in ledger:
            try:
                if ev(ta, env, cnt) != ev(tb, env, cnt):
                    hit = True
                    break
            except Missing:
                continue
        rec["ledger_evals"] = cnt[0]
        if hit:
            rec.update(verdict="differ", stage="ledger")
            out.append(rec)
            continue
        ka = nfkey(ta)
        if ka is not None and ka == nfkey(tb):
            rec.update(verdict="equal", stage="nf")
            out.append(rec)
            continue
        from bv import decide  # the solver is loaded only when a row needs it
        ts = time.perf_counter()
        v, cx = decide(a, b, tmo)
        rec["solver_s"] = round(time.perf_counter() - ts, 4)
        rec.update(verdict=v, stage="solver")
        if v == "differ" and cx:
            # append only if the point reproduces the difference here
            try:
                c2 = [0]
                if ev(ta, cx, c2) != ev(tb, cx, c2):
                    ledger.append(cx)
                    rec["learned"] = True
            except Missing:
                pass
        out.append(rec)
    wall = time.perf_counter() - t0
    me = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    for rec in out:
        print(json.dumps(rec))
    print(json.dumps({"summary": True, "wall_s": round(wall, 4), "vmhwm_kb": max(vm, me), "ledger": len(ledger)}))


if __name__ == "__main__":
    main()
