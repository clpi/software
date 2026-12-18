"""Check Idol's store rewriting (clear/store_main.id, joined after
clear/replay.id's library) against exact/store.py on every component the
store rewrites, the held-out sealed half and the learning half.

For each component: the derivation store.py's derive writes (every step's
path, rule id and swap flag), its final term, and the cost under all nine
of store.py's strategies (seed 99, as _finish uses). Then the totals
_finish records in results/store/store_run.json (sealed_store_final), and
the sealed rewrites in results/store/store_sealed.json, step by step.

usage: store_check.py IDOL PROGRAM.id RESULTS_DIR OUT.json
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
import store as ST  # noqa: E402
from bv import parse  # noqa: E402
from synth import cost  # noqa: E402
from units import sexpr  # noqa: E402
import rules as RU  # noqa: E402

SEED = 99
DOMS = ["u8", "u16", "u32", "u63", "i8", "i16", "i32", "i64", "u64"]


def range_probes(comps, n=3000, seed=20261218):
    """Pieces to take the range of: every subterm of every component under
    its domains, and random pieces over every domain, constants past 32
    bits and the operators zrange reads."""
    out, seen = [], set()

    def subs(t, d):
        if isinstance(t, str) or (t, tuple(sorted(d.items()))) in seen:
            return
        seen.add((t, tuple(sorted(d.items()))))
        out.append((t, d))
        for x in t[1:]:
            subs(x, d)
    for c in comps:
        subs(parse(c["term"]), c["doms"])
    R = random.Random(seed)
    C = ["0", "1", "3", "7", "8", "255", "-1", "-128", "65535", "4294967295", "2147483648",
         str(2**62), str(2**63 - 1), str(-(2**63)), "64", "63", "30"]

    def ex(k):
        if k == 0 or R.random() < .25:
            return R.choice(["x", "y", "z", R.choice(C), str(R.randint(-9, 9))])
        op = R.choice(["+", "-", "*", "neg", "~", "%", "//", ">>", "&", "|", "^", "<<"])
        if op in ("neg", "~"):
            return (op, ex(k - 1))
        if op in ("%", "//"):
            return (op, ex(k - 1), R.choice(["1", "2", "3", "8", "255", "1000003", str(2**40), str(2**63 - 1)]))
        if op == ">>":
            return (op, ex(k - 1), R.choice(["0", "1", "29", "30", "31", "60", "63", "64"]))
        return (op, ex(k - 1), ex(k - 1))
    for _ in range(n):
        d = {v: R.choice(DOMS) for v in ("x", "y", "z") if R.random() < .7}
        out.append((ex(R.randint(1, 5)), {k: v for k, v in d.items() if v != "i64"}))
    return out


def tup(t):
    return t if isinstance(t, (str, int)) else tuple(tup(x) for x in t)


def main():
    idol, prog, res, out_p = sys.argv[1:5]
    store_p = os.path.join(res, "store", "store.json")
    E = json.load(open(store_p))["entries"]
    rules = []
    for e in E:
        if e["family"] != "term":
            continue
        rules.append({"lhs": tup(e["rule"]["lhs"]), "rhs": tup(e["rule"]["rhs"]),
                      "choice": [tuple(c) for c in e["rule"]["choice"]],
                      "premises": [tuple(p) for p in e["premises"]],
                      "instances": e["instances"], "text": e["text"]})
    ids = [ST.rule_id(r) for r in rules]
    assert ids == [e["id"] for e in E if e["family"] == "term"]
    # the four orders store.strategies(rules, seed) builds
    rng = random.Random(SEED)
    orders = [list(range(len(rules))), list(reversed(range(len(rules))))]
    for _ in range(2):
        o = list(range(len(rules)))
        rng.shuffle(o)
        orders.append(o)
    comps = json.load(open(os.path.join(res, "clear", "comps.json")))["components"]

    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        probes = range_probes(comps)
        json.dump({"orders": [[ids[i] for i in o] for o in orders],
                   "ranges": [{"term": sexpr(t), "doms": d} for t, d in probes]}, f)
        ord_p = f.name
    try:
        t0 = time.time()
        with open(store_p, "rb") as a, open(os.path.join(res, "clear", "comps.json"), "rb") as b, \
                open(ord_p, "rb") as c:
            data = a.read() + b.read() + c.read()
        r = subprocess.run([idol, "run", prog], input=data, capture_output=True)
        idol_s = time.time() - t0
    finally:
        os.unlink(ord_p)
    lines = r.stdout.decode().splitlines()
    got = {}
    for ln in lines:
        tag, rest = ln.split(" ", 1)
        if tag in ("C", "D", "F", "R"):
            i, body = (rest.split(" ", 1) + [""])[:2]
            got[(tag, int(i))] = body
    total = lines[-1] if lines else ""

    # Python: the same rewriting, with the orders shuffled the same way;
    # count the range premises its rewriting reaches
    reached = [0]
    holds0 = RU.holds

    def holds(prem, params, ranges):
        reached[0] += prem[0] == "range"
        return holds0(prem, params, ranges)
    RU.holds = holds
    t1 = time.time()
    strats = ST.strategies(rules, seed=SEED)
    names = [n for n, _ in strats]
    want_names = ["bu-best"] + [f"{k}-first-{i}" for i in range(4) for k in ("bu", "td")]
    assert names == ["bu-best"] + [x for i in range(4) for x in (f"bu-first-{i}", f"td-first-{i}")]
    diff = {"derivation": 0, "final": 0, "costs": 0, "missing": 0}
    examples = []
    sc0 = sbest = ssplit = sdec = ssteps = sorient = 0
    for i, c in enumerate(comps):
        t, d = parse(c["term"]), c["doms"]
        x, log = ST.derive(t, rules, d)
        costs = [cost(f(t, d)) for _, f in strats]
        wc = f"{cost(t)} {cost(x)} " + " ".join(str(v) for v in costs)
        wd = f"{len(log)}" + "".join(
            " " + ",".join(str(p) for p in path) + ":" + ("orient" if ri == "orient" else ids[ri]) + f":{sw}"
            for path, _, _, ri, sw in log)
        wf = sexpr(x)
        if ("C", i) not in got:
            diff["missing"] += 1
            continue
        gc = got[("C", i)].rsplit(" ", 1)[0]
        for key, w, g in (("costs", wc, gc), ("derivation", wd, got.get(("D", i))), ("final", wf, got.get(("F", i)))):
            if w != g:
                diff[key] += 1
                if len(examples) < 5:
                    examples.append({"site": c["site"], "what": key, "python": w[:300], "idol": (g or "")[:300]})
        if c["sealed"]:
            sc0 += cost(t)
            sbest += min(costs[0], cost(t))
            ssplit += len(set(costs)) > 1
            if cost(x) < cost(t):
                sdec += 1
                ssteps += sum(1 for st in log if st[3] != "orient")
                sorient += sum(1 for st in log if st[3] == "orient")
    py_s = time.time() - t1
    RU.holds = holds0

    # ranges: Idol's big-integer zrange against rules.hole_range
    rdiff, rbounded = 0, 0
    for i, (t, d) in enumerate(probes):
        w = RU.hole_range(t, d)
        rbounded += w is not None
        ws = "none" if w is None else f"{w[0]} {w[1]}"
        if got.get(("R", i)) != ws:
            rdiff += 1
            if len(examples) < 10:
                examples.append({"range_of": sexpr(t)[:200], "doms": d, "python": ws, "idol": got.get(("R", i))})

    # against the recorded run
    run = json.load(open(os.path.join(res, "store", "store_run.json")))
    sealed = json.load(open(os.path.join(res, "store", "store_sealed.json")))["rewrites"]
    by_site = {c["site"]: i for i, c in enumerate(comps)}
    rec_bad = 0
    for row in sealed:
        i = by_site.get(row["site"])
        want = f"{len(row['derivation'])}" + "".join(
            " " + ",".join(str(p) for p in path) + f":{rid}:{sw}" for path, rid, sw in row["derivation"])
        if i is None or got.get(("D", i)) != want or got.get(("F", i)) != row["after"]:
            rec_bad += 1
    tot = dict(zip(total.split()[1::2], (int(v) for v in total.split()[2::2]))) if total.startswith("T ") else {}
    sf = run["sealed_store_final"]
    ck = run["sealed_final_checked"]
    record = {"cycles_before": [tot.get("sealed_cycles_before"), sf["cycles_before"]],
              "cycles_bu_best": [tot.get("sealed_cycles_bu_best"), sf["cycles_bu_best"]],
              "order_dependent_components": [tot.get("sealed_order_dependent"), sf["order_dependent_components"]],
              "rewritten": [tot.get("sealed_rewritten"), ck["rewritten"]],
              "derivation_steps": [tot.get("sealed_steps"), ck["derivation_steps"]],
              "orientation_steps": [tot.get("sealed_orient_steps"), ck["orientation_steps"]]}
    out = {"components": len(comps), "sealed": sum(c["sealed"] for c in comps), "idol_exit": r.returncode,
           "idol_totals": total, "idol_seconds": round(idol_s, 2), "python_seconds": round(py_s, 2),
           "differences": diff, "examples": examples,
           "range_premises_reached_python": reached[0],
           "range_probes": len(probes), "range_probes_bounded": rbounded, "range_differences": rdiff,
           "python_sealed": {"cycles_before": sc0, "cycles_bu_best": sbest, "order_dependent": ssplit,
                             "rewritten": sdec, "steps": ssteps, "orient_steps": sorient},
           "idol_vs_recorded_run": record,
           "recorded_sealed_rewrites": len(sealed), "recorded_sealed_rewrites_not_reproduced": rec_bad}
    out["ok"] = (r.returncode == 0 and not any(diff.values()) and rec_bad == 0 and rdiff == 0
                 and all(a == b for a, b in record.values()) and tot.get("derive_vs_bu_mismatch") == 0)
    json.dump(out, open(out_p, "w"), indent=1)
    print(json.dumps(out, indent=1))
    sys.exit(0 if out["ok"] else 1)


if __name__ == "__main__":
    main()
