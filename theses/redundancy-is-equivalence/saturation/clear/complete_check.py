"""Check Idol's completion (clear/complete_main.id, then clear/learn_main.id
and the rule prover on its steps) against the completion store.py recorded
in results/store/store_run.json and store.json.

Idol starts from the store's rules before completion (every term rule not
added by it), finds every critical overlap and its probes (drawing values
with Python's own generator, reproduced in Idol), the diverging probes and
their steps, learns rules from the steps, and measures divergence again
with the completed store. Every count must equal the recorded one, and
every rule completion recorded must be learned again.

usage: complete_check.py IDOL COMPLETE.id LEARN.id PROVE.id RESULTS_DIR OUT.json
"""
import json
import os
import subprocess
import sys
import time


def run(idol, prog, data):
    t = time.time()
    r = subprocess.run([idol, "run", prog], input=data, capture_output=True)
    return r.returncode, r.stdout.decode(), r.stderr.decode(), time.time() - t


def main():
    idol, comp_p, learn_p, prove_p, res, out_p = sys.argv[1:7]
    store_p = os.path.join(res, "store", "store.json")
    raw = open(store_p, "rb").read()
    E = [e for e in json.loads(raw)["entries"] if e["family"] == "term"]
    rec = json.load(open(os.path.join(res, "store", "store_run.json")))["completion"]
    base = [e for e in E if e["origin"] != "rule overlaps"]
    nb = len(base)
    assert [e["id"] for e in E[:nb]] == [e["id"] for e in base], "completion rules come last"
    out = {"base_rules": nb, "recorded": rec}
    rc1, txt, err1, s1 = run(idol, comp_p, raw + json.dumps({"base": nb, "rules": nb, "seed": 0, "cap": 2000}).encode())
    steps_json = txt[:txt.rindex("COMPLETION")]
    summ = dict(zip(txt[txt.rindex("COMPLETION"):].split()[1::2], (int(v) for v in txt[txt.rindex("COMPLETION"):].split()[2::2])))
    rc2, tries, err2, s2 = run(idol, learn_p, steps_json.encode() + json.dumps({"set": "overlap", "verdicts": ""}).encode())
    ent = [dict(e, family="term") for e in json.loads(tries)["entries"]] if rc2 == 0 else []
    rc3, ptxt, err3, s3 = run(idol, prove_p, json.dumps({"entries": ent}).encode())
    verdicts = ptxt.splitlines()[0] if ptxt else ""
    rc4, ltxt, err4, s4 = run(idol, learn_p, steps_json.encode() + json.dumps({"set": "overlap", "verdicts": verdicts}).encode())
    learned = [ln.split(" ", 2)[2] for ln in ltxt.splitlines() if ln.startswith("RULE ")]
    have = {e["text"] for e in base}
    added = [t for t in learned if t not in have]
    recorded = [e["text"] for e in E if e["origin"] == "rule overlaps"]
    rc5, mtxt, err5, s5 = run(idol, comp_p, raw + json.dumps({"base": nb, "rules": len(E), "seed": 0, "cap": 2000}).encode())
    after = int(mtxt.split("diverging ")[1].split()[0]) if "diverging " in mtxt else None
    rs = set(recorded)
    out.update({
        "idol": {"rule_overlaps": summ.get("rule_overlaps"), "overlap_probes": summ.get("overlap_probes"),
                 "diverging_before": summ.get("diverging"), "overlap_steps": summ.get("steps"),
                 "rules_added": len(added), "diverging_after_with_recorded_rules": after},
        "idol_exits": [rc1, rc2, rc3, rc4, rc5],
        "prover_summary": ptxt.splitlines()[-1] if ptxt else err3[-300:],
        "learner_summary": ltxt.splitlines()[-1] if ltxt else err4[-300:],
        "recorded_rules_learned": sum(t in set(added) for t in recorded),
        "recorded_rules": len(recorded),
        "idol_only_rules": [t for t in added if t not in rs],
        "same_order_on_recorded_rules": [t for t in added if t in rs] == recorded,
        "seconds": {"probes_and_steps": round(s1, 1), "tries": round(s2, 1), "prove": round(s3, 1),
                    "pick": round(s4, 1), "measure_after": round(s5, 1)}})
    I = out["idol"]
    out["counts_match"] = (I["rule_overlaps"] == rec["rule_overlaps"] and I["overlap_probes"] == rec["overlap_probes"]
                           and I["diverging_before"] == rec["diverging_before"]
                           and I["overlap_steps"] == rec["overlap_steps"] and after == rec["diverging_after"])
    out["ok"] = (all(c == 0 for c in out["idol_exits"]) and out["counts_match"]
                 and out["recorded_rules_learned"] == len(recorded))
    json.dump(out, open(out_p, "w"), indent=1)
    print(json.dumps(out, indent=1))
    sys.exit(0 if out["ok"] else 1)


if __name__ == "__main__":
    main()
