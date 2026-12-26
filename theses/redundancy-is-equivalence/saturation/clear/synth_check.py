"""Check Idol's enumeration round (clear/synth_main.id and the rule prover)
against exact/synth.py.

1. The hash keys: synth_main.id's two tables equal exact/synth.py's H1 and
   H2 (numpy's default_rng(12345)).
2. The search: for every subterm of every component in
   results/clear/comps.json, Idol's candidate (or none) equals the one
   exact/synth.py's own plan, library and lookup give, recorded by
   clear/synth_ref.py in results/clear/synth_ref.txt; and every candidate
   results/synth/synth.json recorded is the one Idol finds for it.
3. The proofs: each Idol candidate goes to Idol's rule prover
   (clear/prove_main.id, a conflict budget per solver call) with every
   input a hole masked to its domain. Idol may prove a candidate only
   where synth.py's exact() (nf, or z3 with a 10 s budget) proved it too,
   and may refute none exact() proved. A candidate over 8- and 16-bit
   variables only (2^24 values at most) is decided by synth_main.id itself
   on every value.
4. The rewriting: synth_main.id rewrites every component as synth.py's
   main does (children first, each node to its proved candidate, three
   more passes), using the verdicts of step 3. A subterm the rewriting
   reaches for the first time is searched there; its candidate is proved
   and the program run again with every verdict known so far, until no
   candidate is left unproved (this file only carries the verdicts
   between the two Idol programs, since the self-hosted driver has no
   imports yet; each run also gets every result the earlier runs found,
   so it builds only the libraries no run built before). Every rewrite synth.json recorded must come out the
   same: component, before, after, cycles, operators and steps.
5. The whole-component recheck: synth.py keeps a rewrite only when the
   whole component, before against after, is proved (nf or z3). Each of
   Idol's rewritten components goes to Idol's prover the same way, and
   synth_main.id also replays the rewrite's certificate (each logged step
   a candidate Idol proved, applied in order to the component, must give
   the rewritten component: a proof by congruence). Idol keeps a rewrite
   its prover proves whole or its certificate proves; none may be refuted
   whole, every certificate must replay, and every recorded rewrite must
   be kept.

usage: synth_check.py IDOL SYNTH.id PROVE.id RESULTS_DIR OUT.json [CONFLICTS]
"""
import json
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "exact"))


def norm(ds):
    return tuple(sorted(x for x in ds.split(",") if x))


def lines(txt, tags):
    out = {}
    for ln in txt.splitlines():
        p = ln.split("\t")
        if p[0] in tags:
            out[(p[1], norm(p[2]))] = p[3]
    return out


def main():
    idol, synth_p, prove_p, res, out_p = sys.argv[1:6]
    conflicts = int(sys.argv[6]) if len(sys.argv) > 6 else 20000
    out = {"conflicts_per_solver_call": conflicts}

    import synth
    src = open(os.path.join(HERE, "synth_main.id")).read()
    tab = {(m.group(1), int(m.group(2))): int(m.group(3)) for m in re.finditer(r"(hkone|hktwo)\[(\d+)\] = (\d+)", src)}
    out["hash_tables_match"] = (all(tab.get(("hkone", i)) == int(v) for i, v in enumerate(synth.H1))
                                and all(tab.get(("hktwo", i)) == int(v) for i, v in enumerate(synth.H2)) and len(tab) == 128)

    comps = open(os.path.join(res, "clear", "comps.json"), "rb").read()
    # (subterm, doms) -> [candidate or "-", verdict or "-"], fed back to each run
    known, passes, exits = {}, [], []
    entries = {}
    t_search = t_prove = 0.0
    while True:
        inp = comps + json.dumps({"known": [[s, d, c, v] for (s, d), (c, v) in known.items()]}).encode()
        t0 = time.time()
        r = subprocess.run([idol, "run", synth_p], input=inp, capture_output=True)
        t_search += time.time() - t0
        exits.append(r.returncode)
        txt = r.stdout.decode()
        tl = [ln for ln in txt.splitlines() if ln.startswith("T ")]
        tw = tl[0].split()[1:] if tl else []
        summ = dict(zip(tw[::2], (int(v) for v in tw[1::2])))
        rules = {"entries": [json.loads(ln[2:]) for ln in txt.splitlines() if ln.startswith("R\t")]}
        for ln in txt.splitlines():
            p = ln.split("\t")
            if p[0] in ("S", "S2") and (p[1], p[2]) not in known:
                known[(p[1], p[2])] = [p[3], "-"]
        for ln in txt.splitlines():
            p = ln.split("\t")
            if p[0] == "V":
                known[(p[1], p[2])][1] = p[3]
        passes.append({"new_candidates": len(rules["entries"]), **summ})
        if not rules["entries"] or len(passes) > 20 or r.returncode != 0:
            break
        rules["conflicts"] = conflicts
        t1 = time.time()
        pr = subprocess.run([idol, "run", prove_p], input=json.dumps(rules).encode(), capture_output=True)
        t_prove += time.time() - t1
        exits.append(pr.returncode)
        pl = pr.stdout.decode().splitlines()
        verdicts = pl[0] if pl else ""
        if len(verdicts) != len(rules["entries"]):
            break
        for e, v in zip(rules["entries"], verdicts):
            known[(e["subterm"], e["doms"])] = [e["candidate"], v]
            entries[(e["subterm"], e["doms"])] = e
    out["passes"] = passes
    out["idol_search_seconds"] = round(t_search, 1)
    out["idol_prove_seconds"] = round(t_prove, 1)
    out["idol"] = passes[-1]

    first = lines(txt, ("S",))
    every = lines(txt, ("S", "S2"))
    P = lines(open(os.path.join(res, "clear", "synth_ref.txt")).read(), ("S",))
    allk = set(P) | set(first)
    out["reference"] = {"subterms": len(P), "idol_subterms": len(first), "same_set": set(P) == set(first),
                        "differing_count": sum(1 for k in allk if first.get(k) != P.get(k)),
                        "differing": [[k[0], list(k[1]), first.get(k), P.get(k)] for k in sorted(allk)
                                      if first.get(k) != P.get(k)][:20],
                        "reached_by_rewriting": len(every) - len(first)}

    S = json.load(open(os.path.join(res, "synth", "synth.json")))
    rec = {(c["subterm"], tuple(f"{x}={v}" for x, v in sorted(c["doms"].items()))): c for c in S.get("candidates", [])}
    out["recorded"] = {"candidates": len(rec), "found_by_idol": sum(1 for k in rec if k in every),
                       "same_candidate": sum(1 for k, c in rec.items() if every.get(k) == c["candidate"])}

    kn = {(s, norm(d)): v for (s, d), (c, v) in known.items()}
    mat, false_proofs, missed = {}, [], []
    for k, c in every.items():
        if c == "-":
            continue
        v = kn.get(k, "?")
        how = rec[k]["proof"] if k in rec else "not recorded"
        mat.setdefault(v, {}).setdefault(how, 0)
        mat[v][how] += 1
        if v in ("P", "E") and how == "differ":
            false_proofs.append(k)
        if v in ("R", "X") and how in ("nf", "solver"):
            missed.append(k)
    vs = [kn.get(k, "?") for k, c in every.items() if c != "-"]
    out["undecided"] = [dict(entries[k], exact=rec[(k[0], norm(k[1]))]["proof"] if (k[0], norm(k[1])) in rec else None)
                        for k, (c, v) in known.items() if v == "N"]
    out["proofs"] = {"candidates": len(vs), "idol_vs_exact": mat,
                     "idol_proves_exact_refutes": len(false_proofs), "idol_refutes_exact_proves": len(missed),
                     "proved_by_idol": vs.count("P") + vs.count("E"), "proved_on_every_value": vs.count("E"),
                     "refuted_by_idol": vs.count("R") + vs.count("X"),
                     "undecided_by_idol": vs.count("N"), "unproved_left": vs.count("?")}

    W, L = {}, {}
    for ln in txt.splitlines():
        p = ln.split("\t")
        if p[0] == "W":
            W[p[1]] = {"cycles": [int(p[2]), int(p[3])], "ops": [int(p[4]), int(p[5])], "before": p[6], "after": p[7]}
        elif p[0] == "L":
            L.setdefault(p[1], []).append([p[2], p[3]])
    rows = {r["site"]: r for r in S["rewrites"]}
    same = [s for s, r in rows.items() if s in W and W[s]["before"] == r["before"] and W[s]["after"] == r["after"]
            and W[s]["cycles"] == r["cycles"] and W[s]["ops"] == r["ops"]
            and L.get(s) == [[st["from"], st["to"]] for st in r["steps"]]]
    # the whole-component recheck, in Idol: each rewritten component, before
    # against after (inputs masked to their domains), goes to Idol's prover;
    # only a proved one is kept, as synth.py keeps only an nf or solver proof
    Q = [json.loads(ln[2:]) for ln in txt.splitlines() if ln.startswith("Q\t")]
    t2 = time.time()
    pr = subprocess.run([idol, "run", prove_p], input=json.dumps({"entries": Q, "conflicts": conflicts}).encode(),
                        capture_output=True)
    out["idol_whole_seconds"] = round(time.time() - t2, 1)
    exits.append(pr.returncode)
    pl = pr.stdout.decode().splitlines()
    wv = pl[0] if pl and len(pl[0]) == len(Q) else "?" * len(Q)
    whole = {q["site"]: v for q, v in zip(Q, wv)}
    # the certificate: the logged steps, each a candidate Idol's prover
    # proved, replayed from the component give the rewritten component
    chain = {ln.split("\t")[1]: ln.split("\t")[2] == "1" for ln in txt.splitlines() if ln.startswith("C\t")}
    kept = {s for s, v in whole.items() if v == "P" or chain.get(s)}
    cyc_after = passes[-1].get("cycles_before", 0) - sum(W[s]["cycles"][0] - W[s]["cycles"][1] for s in kept)
    out["rewrites"] = {"recorded": len(rows), "idol_cheaper_components": len(W), "same_as_recorded": len(same),
                       "recorded_not_same": sorted(set(rows) - set(same))[:20],
                       "whole_checked": len(Q),
                       "whole_verdicts": {v: list(wv).count(v) for v in sorted(set(wv))},
                       "certificates_replayed": sum(1 for v in chain.values() if v),
                       "certificates_failed": sorted(s for s, v in chain.items() if not v),
                       "proved_whole_by_prover": sum(1 for v in wv if v == "P"),
                       "proved_by_certificate_only": sum(1 for s in kept if whole.get(s) != "P"),
                       "refuted_whole": sorted(s for s, v in whole.items() if v == "R"),
                       "kept_after_whole_check": len(kept),
                       "kept_same_as_recorded": len(kept & set(rows)) == len(kept) == len(rows),
                       "recorded_not_kept": sorted(set(rows) - kept),
                       "kept_not_recorded": sorted(kept - set(rows)),
                       "dropped": {s: whole.get(s) for s in sorted(set(W) - kept)},
                       "cycles_after_whole_check": cyc_after,
                       "recorded_cycles_after": S["stats"]["cycles_after"],
                       "recorded_whole_checks": S["stats"]["whole_proofs"]}
    out["exits"] = exits
    out["ok"] = (out["hash_tables_match"] and all(e == 0 for e in exits) and out["reference"]["same_set"]
                 and out["reference"]["differing_count"] == 0
                 and out["recorded"]["same_candidate"] == out["recorded"]["candidates"]
                 and out["proofs"]["unproved_left"] == 0 and not false_proofs and not missed
                 and len(same) == len(rows) and passes[-1]["new_candidates"] == 0
                 and len(wv) == len(Q) and "?" not in wv and not (set(rows) - kept)
                 and "R" not in wv and all(chain.get(s) for s in W))
    json.dump(out, open(out_p, "w"), indent=1)
    print(json.dumps(out, indent=1))
    sys.exit(0 if out["ok"] else 1)


if __name__ == "__main__":
    main()
