"""Check Idol's rule learner (clear/learn_main.id with clear/prove_main.id)
against exact/rules.py learn() on the store's round-0 steps.

Two checks. First the tries: every candidate rule learn() would prove, in
learn()'s order (generalized sides, fitted choice, premises), from the
Python learner's own code path and from Idol, compared one by one. Then
the rules: Idol's prover decides the tries, Idol picks each group's first
proved try, and the result is compared with the rules round 0 recorded in
results/store/store.json (z3 decided them there, with time limits).

usage: learn_check.py IDOL LEARN.id PROVE.id RESULTS_DIR OUT.json
"""
import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "exact"))
import rules as RU  # noqa: E402
from bv import parse  # noqa: E402


def j(t):
    if isinstance(t, str):
        return t
    if t[0] == "#lit":
        return ["#lit", t[1]]
    return [t[0], *[j(x) for x in t[1:]]]


def py_tries(steps):
    """learn()'s groups and tries, by its own functions, without proving."""
    groups = {}
    for st in steps:
        lhs, rhs, params, holes = RU.generalize(st["a"], st["b"])
        key = (RU.shape(lhs), RU.shape(rhs))
        groups.setdefault(key, []).append({"lhs": lhs, "rhs": rhs, "params": params, "holes": holes,
                                           "ranges": {h: RU.hole_range(p, st["doms"]) for h, p in holes.items()}})
    out, ok_groups = [], 0
    for gi, (key, insts) in enumerate(groups.items(), 1):
        choice = RU.fit([(g["lhs"], g["rhs"], g["params"]) for g in insts])
        if choice is None:
            continue
        req = RU.needs(choice)
        if not all(RU.holds((r, p), g["params"], g["ranges"]) for g in insts for r, p in req):
            continue
        ok_groups += 1
        pool = [p for p in RU.premise_pool(insts) if (p[0], p[1]) not in req]
        eqs = [p for p in pool if p[0] == "eqp"]
        rest = [p for p in pool if p[0] != "eqp"]
        pairs = [[p, q] for i, p in enumerate(rest) for q in rest[i + 1:]][:40]
        tries = [[]] + [[p] for p in pool] + ([eqs] if len(eqs) > 1 else []) + \
            [eqs + [p] for p in rest if eqs] + pairs + ([pool] if len(pool) > 1 else [])
        for extra in tries:
            out.append({"group": gi, "rule": {"lhs": j(insts[0]["lhs"]), "rhs": j(insts[0]["rhs"]),
                                              "choice": [list(c) for c in choice],
                                              "premises": [list(p) for p in sorted(req) + extra]}})
    return out, len(groups)


def run(idol, prog, data):
    r = subprocess.run([idol, "run", prog], input=data, capture_output=True)
    return r.returncode, r.stdout.decode(), r.stderr.decode()


def main():
    idol, learn_p, prove_p, res, out_p = sys.argv[1:6]
    S = json.load(open(os.path.join(res, "clear", "learn_steps.json")))
    raw = open(os.path.join(res, "clear", "learn_steps.json"), "rb").read()
    E = [e for e in json.load(open(os.path.join(res, "store", "store.json")))["entries"] if e["family"] == "term"]
    out = {"sets": {}}
    ok = True
    learned = {}
    for name in ("enumeration", "discovered"):
        steps = [{"a": parse(s["a"]), "b": parse(s["b"]), "doms": s["doms"]} for s in S[name]]
        t0 = time.time()
        want, ngroups = py_tries(steps)
        py_s = time.time() - t0
        t0 = time.time()
        rc, txt, err = run(idol, learn_p, raw + json.dumps({"set": name, "verdicts": ""}).encode())
        got = json.loads(txt)["entries"] if rc == 0 else []
        got = [{k: v for k, v in e.items() if k != "family"} for e in got]
        idol_learn_s = time.time() - t0
        tries_diff = sum(1 for a, b in zip(want, got) if a != b) + abs(len(want) - len(got))
        first_diff = next(({"python": a, "idol": b} for a, b in zip(want, got) if a != b), None)
        # Idol proves the tries, a group's later tries skipped once one is proved
        t0 = time.time()
        rc2, ptxt, perr = run(idol, prove_p, json.dumps({"entries": [dict(e, family="term") for e in got]}).encode())
        prove_s = time.time() - t0
        verdicts = ptxt.splitlines()[0] if ptxt else ""
        rc3, ltxt, lerr = run(idol, learn_p, raw + json.dumps({"set": name, "verdicts": verdicts}).encode())
        rules = [ln.split(" ", 2) for ln in ltxt.splitlines() if ln.startswith("RULE ")]
        learned[name] = [(int(n), t) for _, n, t in rules]
        out["sets"][name] = {"steps": len(steps), "groups_python": ngroups, "tries_python": len(want),
                             "tries_idol": len(got), "tries_differing": tries_diff, "first_difference": first_diff,
                             "idol_exits": [rc, rc2, rc3], "idol_summary": ltxt.splitlines()[-1] if ltxt else lerr[-300:],
                             "prover_summary": ptxt.splitlines()[-1] if ptxt else perr[-300:],
                             "verdicts": {c: verdicts.count(c) for c in "PRNS"},
                             "seconds": {"python_tries": round(py_s, 1), "idol_tries": round(idol_learn_s, 2),
                                         "idol_prove": round(prove_s, 1)}}
        ok = ok and rc == 0 and rc2 == 0 and rc3 == 0 and tries_diff == 0
    # against round 0 as recorded: the enumeration rules, then the
    # discovered rules not already in the store
    rec_enum = [(e["instances"], e["text"]) for e in E if e["origin"] == "enumeration steps"]
    rec_disc = [(e["instances"], e["text"]) for e in E if e["origin"] == "compiler-miss discovery"]
    have = {t for _, t in learned["enumeration"]}
    idol_disc = [(n, t) for n, t in learned["discovered"] if t not in have]
    for name, rec, got in (("enumeration", rec_enum, learned["enumeration"]), ("discovered", rec_disc, idol_disc)):
        rs, gs = set(rec), set(got)
        out["sets"][name]["rules"] = {"recorded": len(rec), "idol": len(got), "same_in_order": rec == got,
                                      "only_recorded": sorted(rs - gs)[:20], "only_idol": sorted(gs - rs)[:20],
                                      "only_recorded_count": len(rs - gs), "only_idol_count": len(gs - rs)}
    out["ok"] = ok
    json.dump(out, open(out_p, "w"), indent=1)
    print(json.dumps(out, indent=1)[:6000])
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
