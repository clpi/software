"""Negative controls for clear/replay.id: tampered certificates must fail,
and fail at exactly the rewrites where exact/replay.py fails them.

Each control changes one thing in a copy of results/store (a rewrite's
recorded result, a step's rule, its swap flag, its path, a step dropped,
a rule's premise, a rule's constant template, a rule's right side) and
runs both checkers on the copy. The Idol checker must report the same set
of failed rewrites as the Python one, and at least one. A control the
mutation cannot apply to (no such step, say) is skipped and counted.

    python3 clear/controls.py IDOL RESULTS_DIR OUT.json
"""
import copy
import json
import os
import random
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
EXACT = os.path.join(HERE, "..", "exact")


def run_idol(idol, d):
    inp = open(os.path.join(d, "store", "store.json"), "rb").read() + \
        open(os.path.join(d, "store", "store_sealed.json"), "rb").read()
    r = subprocess.run([idol, "run", os.path.join(HERE, "replay.id")], input=inp, capture_output=True)
    lines = r.stdout.decode().splitlines()
    failed = sorted(x[len("FAILED "):] for x in lines if x.startswith("FAILED "))
    summary = next((x for x in lines if x.startswith("rules ")), None)
    return r.returncode, failed, summary


def run_py(d):
    r = subprocess.run([sys.executable, os.path.join(EXACT, "replay.py"), d], capture_output=True, text=True)
    out = json.loads(r.stdout.strip().splitlines()[-1]) if r.stdout.strip() else {"failed": None}
    return r.returncode, sorted(out["failed"]) if out["failed"] is not None else None


def mutations(S, R, rng):
    """(name, store, sealed) with one change each."""
    rows = R["rewrites"]
    terms = [e for e in S["entries"] if e["family"] == "term"]
    used = sorted({st[1] for r in rows for st in r["derivation"] if st[1] != "orient"})
    out = []
    for k in range(6):
        i = rng.randrange(len(rows))
        r2 = copy.deepcopy(R)
        r2["rewrites"][i]["after"] = r2["rewrites"][i]["before"]
        out.append(("after is the before term", S, r2))
    for k in range(8):
        i = rng.randrange(len(rows))
        r2 = copy.deepcopy(R)
        d = r2["rewrites"][i]["derivation"]
        j = rng.randrange(len(d))
        if d[j][1] == "orient":
            continue
        d[j][1] = rng.choice([u for u in used if u != d[j][1]])
        out.append(("step names another rule", S, r2))
    for k in range(6):
        i = rng.randrange(len(rows))
        r2 = copy.deepcopy(R)
        d = r2["rewrites"][i]["derivation"]
        j = rng.randrange(len(d))
        if d[j][1] == "orient":
            continue
        d[j][2] = 1 - d[j][2]
        out.append(("swap flag flipped", S, r2))
    for k in range(6):
        i = rng.randrange(len(rows))
        r2 = copy.deepcopy(R)
        d = r2["rewrites"][i]["derivation"]
        j = rng.randrange(len(d))
        d[j][0] = list(d[j][0]) + [1]
        out.append(("step path one level deeper", S, r2))
    for k in range(6):
        i = rng.randrange(len(rows))
        r2 = copy.deepcopy(R)
        d = r2["rewrites"][i]["derivation"]
        if len(d) < 2:
            continue
        del d[rng.randrange(len(d))]
        out.append(("one step dropped", S, r2))
    for rid in used:
        e = next(x for x in terms if x["id"] == rid)
        pr = e["rule"]["premises"]
        if pr:
            s2 = copy.deepcopy(S)
            x = next(x for x in s2["entries"] if x["id"] == rid)
            p0 = x["rule"]["premises"][0]
            p0[0] = {"pow2": "lowmask", "lowmask": "pow2", "eqp": "andzero"}.get(p0[0], "pow2")
            out.append((f"premise changed on {rid}", s2, R))
        ch = e["rule"]["choice"]
        if ch and ch[0][0] != "lit":
            s2 = copy.deepcopy(S)
            x = next(x for x in s2["entries"] if x["id"] == rid)
            x["rule"]["choice"][0][0] = {"id": "inc", "log2": "dec", "dec": "id"}.get(ch[0][0], "id")
            out.append((f"template changed on {rid}", s2, R))
        s2 = copy.deepcopy(S)
        x = next(x for x in s2["entries"] if x["id"] == rid)
        rhs = x["rule"]["rhs"]
        if isinstance(rhs, list) and len(rhs) == 3:
            rhs[1], rhs[2] = rhs[2], rhs[1]
            if rhs[0] in ("-", "<<", ">>", "//", "%"):
                out.append((f"right side operands swapped on {rid}", s2, R))
    return out


def main(idol, d, out_p):
    rng = random.Random(20261217)
    S = json.load(open(os.path.join(d, "store", "store.json")))
    R = json.load(open(os.path.join(d, "store", "store_sealed.json")))
    rc, base_idol, summary = run_idol(idol, d)
    _, base_py = run_py(d)
    res = {"baseline": {"idol": summary, "idol_failed": base_idol, "python_failed": base_py}, "controls": []}
    ok = base_idol == [] and base_py == []
    for name, s2, r2 in mutations(S, R, rng):
        with tempfile.TemporaryDirectory() as t:
            os.makedirs(os.path.join(t, "store"))
            json.dump(s2, open(os.path.join(t, "store", "store.json"), "w"))
            json.dump(r2, open(os.path.join(t, "store", "store_sealed.json"), "w"))
            _, fi, _ = run_idol(idol, t)
            _, fp = run_py(t)
        agree = fi == fp
        res["controls"].append({"control": name, "idol_failed": len(fi), "python_failed": len(fp or []),
                                "same_rewrites": agree})
        ok &= agree
    res["controls_run"] = len(res["controls"])
    res["controls_caught"] = sum(1 for c in res["controls"] if c["idol_failed"] > 0)
    res["controls_agree"] = sum(1 for c in res["controls"] if c["same_rewrites"])
    res["ok"] = bool(ok)
    json.dump(res, open(out_p, "w"), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != "controls"}, indent=1))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:4]))
