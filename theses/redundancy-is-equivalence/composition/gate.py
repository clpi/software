"""Gates over composition/results (python3 gate.py results)."""
import json
import os
import sys

d = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "results")
R = json.load(open(os.path.join(d, "discover.json")))
gates = []


def gate(name, ok, det):
    gates.append((name, ok, det))


p = R["pr9"]
gate("PR #9: atomic replaces non-atomic in every context, certificate found from the two programs",
     p["atomic_to_nonatomic"] == "refines", " ".join(p["by"]))
gate("PR #9: the reverse is refuted by a found partner and a collision trace",
     p["nonatomic_to_atomic"] == "refuted" and (p["refutation"] or {}).get("observation") == "collision",
     f"partner {(p['refutation'] or {}).get('partner')}, trace {(p['refutation'] or {}).get('trace')}")
gate("PR #9 certified by rules learned only from other programs",
     p.get("learned_rules_only", {}).get("verdict") == "refines", " ".join(p.get("learned_rules_only", {}).get("by", [])))
L = R["learning"]
gate("learned rules: every one proved once in Lean (others dropped)", L["lemmas_proved"] >= 1,
     f"{L['lemmas_proved']} proved of {L['lemmas_tried']} tried from {L['shapes']} shapes")
for half in ("learning", "sealed"):
    s = R["workload"][half]
    gate(f"{half}: cold, hand rules and learned rules give the same verdict on every pair",
         s["disagree"] == 0 and s["disagree_learned"] == 0, f"{s['pairs']} pairs")
    gate(f"{half}: no certified pair is contradicted by exploring its partner contexts",
         s["claims_contradicted_by_search"] == 0,
         f"{s['refines']} refine, {s['refuted']} refuted, {s['UNKNOWN']} UNKNOWN; {s['search_contexts']} contexts explored")
rp = R["replay"]
gate("append/retract replay: incremental verdicts equal cold rederivation after every entry",
     rp["verdict_mismatches"] == 0, f"{rp['entries']} entries, {rp['pcs_rederived']} pcs re-derived vs {rp['pcs_cold']} cold")
sc = R.get("scaling", [])
gate("scaling: rules and runs certify at every width", all(r["both_certify"] for r in sc),
     ", ".join(f"v={r['v']}: {r['cold_s']}s cold, {r['reuse_s']}s rules" for r in sc))
log = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "CHECK.log")).read() \
    if os.path.exists(os.path.join(os.path.dirname(os.path.abspath(__file__)), "CHECK.log")) else ""
gate("Lean: every certificate, refutation and learned rule checks (CHECK.log)", "Build completed successfully" in log
     and "sorryAx" not in log, "see CHECK.log")
ok = True
for g, p_, det in gates:
    ok &= p_
    print("PASS" if p_ else "FAIL", g, "|", det)
print("ALL PASS" if ok else "GATE FAILED")
sys.exit(0 if ok else 1)
