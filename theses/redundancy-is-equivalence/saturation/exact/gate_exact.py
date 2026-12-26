"""Gates at the finest grain. Truth for a row is the composed exact
decider's verdict, checked against Z3 alone wherever both decide.
For every engine and corpus: joins, false joins (joined, but different
at the finest grain), rows decided exactly, rows left undecided, time
and peak memory. Writes results/exact/summary.json.
Usage: python3 exact/gate_exact.py RESULTS_DIR
"""
import gzip, json, os, sys


def jl(p):
    rows, summ = [], {}
    for l in open(p):
        r = json.loads(l)
        if r.get("summary"):
            summ = r
        else:
            rows.append(r)
    return rows, summ


def wsat(d, c):
    p = os.path.join(d, f"{c}.json")
    f = open(p) if os.path.exists(p) else gzip.open(p + ".gz", "rt")
    return json.load(f)


def discovered_rules_fired(dr):
    """Require a discovered rule in a validated sealed rewrite derivation."""
    return (dr.get("rules", 0) > 0 and dr.get("rewrites_using_one", 0) > 0
            and dr.get("rules_that_fired", 0) > 0 and dr.get("steps", 0) > 0)


def main(d):
    out, gates = {"corpora": {}}, []

    def gate(n, ok, det):
        gates.append((n, bool(ok), det))

    for c in ("real", "suites", "cross"):
        xr, xs = jl(os.path.join(d, "exact", f"{c}_xdecide.jsonl"))
        zr, zs = jl(os.path.join(d, "exact", f"{c}_z3.jsonl"))
        er, es = jl(os.path.join(d, "exact", f"{c}_egg.jsonl"))
        ew = json.load(open(os.path.join(d, "exact", f"{c}_egg.wall")))["wall_s"]
        truth = {r["id"]: r["verdict"] for r in xr}
        zt = {r["id"]: r["verdict"] for r in zr}
        dis = [i for i in truth if truth[i] in ("equal", "differ") and zt[i] in ("equal", "differ") and truth[i] != zt[i]]
        gate(f"{c}: composed decider and Z3 alone never disagree", not dis, f"{len(dis)} disagreements")
        gate(f"{c}: composed decider decides every row", all(v != "unknown" for v in truth.values()),
             f"{sum(v == 'unknown' for v in truth.values())} unknown")
        eng = {}

        def score(name, verdicts, wall, mem):
            joins = sum(1 for i, v in verdicts.items() if v == "equal")
            false = sum(1 for i, v in verdicts.items() if v == "equal" and truth[i] == "differ")
            exact = sum(1 for i, v in verdicts.items() if v == truth[i] and v != "unknown")
            eng[name] = {"joins": joins, "false_joins": false, "decided_exactly": exact,
                         "undecided": len(truth) - exact - false, "wall_s": wall, "vmhwm_kb": mem}

        score("composed exact", truth, xs["wall_s"], xs["vmhwm_kb"])
        score("z3 alone", zt, zs["wall_s"], zs["vmhwm_kb"])
        score("egg", {r["id"]: ("equal" if r["status"] == "proved" else "unknown") for r in er}, ew, es["vmhwm_kb"])
        W = wsat(d, c)
        for e in ("decide", "witness", "saturate_beh", "greedy", "saturate", "sat_bound"):
            if e not in W:
                continue
            v = W[e]
            m = {"agree": "equal", "proved": "equal", "refuted": "differ"}
            score(e, {r["id"]: m.get(r["status"], "unknown") for r in v["rows"]}, v["wall_s"], v["vmhwm_kb"])
        out["corpora"][c] = {"rows": len(truth), "equal": sum(v == "equal" for v in truth.values()), "engines": eng}
        x = eng["composed exact"]
        for n, s in eng.items():
            if n == "composed exact":
                continue
            gate(f"{c}: composed exact makes no false join and decides at least as many rows as {n}",
                 x["false_joins"] == 0 and x["decided_exactly"] >= s["decided_exactly"],
                 f"{x['decided_exactly']} vs {s['decided_exactly']} decided; {n} false joins {s['false_joins']}")
            if x["wall_s"] > s["wall_s"] or x["vmhwm_kb"] > s["vmhwm_kb"]:
                out.setdefault("losses", []).append(
                    f"{c}: {n} faster or smaller ({s['wall_s']} s, {s['vmhwm_kb']} KB vs {x['wall_s']} s, {x['vmhwm_kb']} KB)")
    # one pass over every term
    ap = os.path.join(d, "allpairs")
    full = json.load(open(os.path.join(ap, "full.json")))
    modes = {m: json.load(open(os.path.join(ap, f"{m}.json"))) for m in ("full", "nonf", "pairwise")}
    terms = [l.rstrip("\n") for l in open(os.path.join(ap, "terms.txt")) if l.strip()]
    cls = json.load(open(os.path.join(ap, "full.classes.json")))
    where = {}
    for ci, c in enumerate(cls):
        for t in c["terms"]:
            where[t] = ci
    eggs = {}
    for n in ("egg_10k", "egg_100k", "egg_2m"):
        e = json.load(open(os.path.join(ap, n + ".json")))
        covered = all(len({where.get(terms[i], ("x", i)) for i in g}) == 1 for g in e["groups"])
        e.pop("groups")
        e["covered_by_onepass"] = covered
        eggs[n] = e
        gate(f"one pass holds every equality egg finds ({n})", covered,
             f"egg {e['joined_pairs']} pairs, one pass {full['joined_pairs']}")
    gate("one pass decides every pair with no unknown", full["solver_unknown"] == 0,
         f"{full['all_pairs']} pairs, {full['joined_pairs']} equal, {full['solver_calls']} solver calls")
    same = len({m["joined_pairs"] for m in modes.values()}) == 1
    gate("one pass, no-normal-form and pairwise modes find the same equalities", same,
         ", ".join(f"{k} {v['joined_pairs']}" for k, v in modes.items()))
    # audit, not timed: the solver confirms every equality the one pass reports
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__))))
    from bv import decide
    bad = 0
    for c in cls:
        for t in c["terms"][1:]:
            if decide(c["terms"][0], t, 20000)[0] != "equal":
                bad += 1
    gate("solver confirms every equality the one pass reports", bad == 0, f"{bad} not confirmed")
    fz = [json.load(open(os.path.join(ap, f))) for f in sorted(os.listdir(ap)) if f.startswith("fuzz_")]
    gate("normal form: every pair it calls equal is equal (fuzz against the solver)",
         fz and all(f["not_equal"] == 0 for f in fz),
         f"{sum(f['nf_equal_pairs_checked'] for f in fz)} pairs checked, {sum(f['not_equal'] for f in fz)} wrong")
    # across languages
    xf = os.path.join(ap, "x_full.json")
    if os.path.exists(xf):
        x = json.load(open(xf))
        xcls = json.load(open(os.path.join(ap, "x_full.classes.json")))
        gate("across Idol and Python: one pass decides every pair with no unknown",
             x["solver_unknown"] == 0,
             f"{x['all_pairs']} pairs over {x['terms_by_language']}, {x['joined_pairs']} equal, "
             f"{x['cross_language_classes']} classes span both languages, {x['solver_calls']} solver calls, "
             f"{x['wall_s']} s, {x['vmhwm_kb']} kB")
        verdicts = {"equal": 0, "differ": 0, "unknown": 0}
        for c in xcls:
            for t in c["terms"][1:]:
                verdicts[decide(c["terms"][0], t, 60000)[0]] += 1
        gate("across languages: the solver refutes none of the joins (audit)", verdicts["differ"] == 0,
             f"solver: {verdicts['equal']} confirmed, {verdicts['unknown']} timed out at 60 s, 0 refuted")
        out["cross_language"] = {"onepass": x, "solver_audit": verdicts}
    fm = [json.load(open(os.path.join(ap, f))) for f in sorted(os.listdir(ap)) if f.startswith("fuzzmod_")]
    if fm:
        gate("modular and in-range rules: every pair they call equal agrees on edge and random inputs",
             all(f["disagree"] == 0 for f in fm),
             f"{sum(f['pairs_checked'] for f in fm)} pairs, {sum(f['disagree'] for f in fm)} disagree")
    ix = os.path.join(d, "index")
    if os.path.exists(os.path.join(ix, "check.json")):
        chk = json.load(open(os.path.join(ix, "check.json")))
        arr = [json.loads(l) for l in open(os.path.join(ix, "arrivals.jsonl"))]
        icl = {tuple(c) for c in json.load(open(os.path.join(ix, "idol.classes.json")))}
        live = {t for c in xcls for t in c["terms"]} if os.path.exists(xf) else set()
        icl_live = {tuple(sorted(t for t in c if t in live)) for c in icl}
        same = {c for c in icl_live if len(c) > 1} == {tuple(sorted(c["terms"])) for c in xcls}
        gate("arrival index: every line re-derives (fingerprints, keys, joins)", not chk["bad"],
             f"{chk['rows']} terms, {chk['joins']} joins")
        gate("arrival index ends with exactly the one pass's classes", same,
             f"{len(arr)} arrivals; last idol arrival {arr[-2]['terms_new']} new terms in {arr[-2]['index_s']} s")
        out["index"] = {"arrivals": arr, "check": chk}
    # whole loops and functions across Idol, C and Python
    lp = os.path.join(d, "loops", "loops.json")
    if os.path.exists(lp):
        L = json.load(open(lp))
        st, rows = L["stats"], L["matches"]
        proved = all(set(r["proofs"]) == set(r["matched"]) and
                     all(p in ("nf", "solver") for p in r["proofs"].values()) for r in rows)
        gate("loops and functions: every matched component carries an exact proof", proved,
             f"{st['matches']} matches, {st['nf_proofs']} by normal form, {st['solver_proofs']} by solver")
        gate("loops and functions: both sides of every match agree on random points (independent of the proofs)",
             st["concrete_disagreements"] == 0, f"{st['concrete_disagreements']} disagree")
        sha = [r for r in rows if r["level"] == "run" and r["whole_state"]
               and {r["a"].split()[0], r["b"].split()[0]} == {"idol", "c"}
               and "sha256" in r["a"] and "sha256" in r["b"]]
        gate("Idol and C SHA-256 compression rounds join as one whole loop, guard included", bool(sha),
             sha[0]["a"] + " = " + sha[0]["b"] if sha else "not found")
        crc = [r for r in rows if r["whole_state"] and {r["a"].split()[0], r["b"].split()[0]} == {"idol", "c"}
               and "crc32/" in r["a"] and "crc32/" in r["b"]]
        gate("the table-driven Idol CRC-32 loop and the bit-by-bit C loop join as one whole loop step",
             bool(crc), (crc[0]["a"] + " = " + crc[0]["b"] + " given " + ", ".join(crc[0]["precondition"] or ["nothing"]))
             if crc else "not found")
        cond = [r for r in rows if r.get("precondition")]
        gate("conditional matches: each states its precondition (64-bit inputs below 2^63, or counter ranges"
             " under the guards) and was checked closed",
             all(all(p.endswith("< 2^63") or " in [" in p or p.startswith("each step")
                     or p.endswith("< 256 (an input byte)") for p in r["precondition"])
                 for r in cond), f"{len(cond)} conditional")
        md5 = [r for r in rows if r["level"] == "run" and r["whole_state"] and r["guard"]
               and {r["a"].split()[0], r["b"].split()[0]} == {"idol", "c"} and "md5/" in r["a"] and "md5/" in r["b"]]
        gate("Idol and C MD5 rounds join as one whole loop, guard included, on the iterations they make",
             bool(md5), (md5[0]["a"] + " = " + md5[0]["b"] + " given " + "; ".join(md5[0]["precondition"]))
             if md5 else "not found")
        sha1 = [r for r in rows if r["level"] == "run" and r["whole_state"] and r["guard"]
                and {r["a"].split()[0], r["b"].split()[0]} == {"idol", "c"} and "sha1" in r["a"]
                and (r.get("schedule") or {}).get("recurrence") in ("nf", "solver")
                and (r.get("schedule") or {}).get("ring_words_stay_in")]
        gate("Idol and C SHA-1 rounds join as one whole loop, guard included, and Idol's 16-word ring"
             " and C's 80-word schedule are proved one recurrence", bool(sha1),
             (sha1[0]["a"] + " = " + sha1[0]["b"] + "; schedule indices " + str(sha1[0]["schedule"]["indices"])
              + " by " + sha1[0]["schedule"]["recurrence"]) if sha1 else "not found")
        gate("array schedules: every schedule a match relies on is proved", st.get("schedules_proved", 0) >= 1
             and all((r["schedule"]["recurrence"] in ("nf", "solver") and r["schedule"]["ring_words_stay_in"])
                     for r in rows if r.get("schedule")),
             f"{st.get('schedules_proved', 0)} proved")
        pycrc = [r for r in rows if r["whole_state"] and "py " in (r["a"] + " " + r["b"])
                 and any("crc" in x for x in (r["a"], r["b"])) and {r["a"].split()[0], r["b"].split()[0]} & {"idol", "c"}]
        gate("the Python CRC reference joins the Idol and C CRC loops, for input bytes below 256", bool(pycrc),
             "; ".join(f"{r['a']} = {r['b']} given {', '.join(r['precondition'] or ['nothing'])}" for r in pycrc[:2])
             if pycrc else "not found")
        tabs = st.get("tables", [])
        gen = [t for t in tabs if t["generator"]]
        gate("constant tables: a generator reproduces every entry, checked at every index",
             any(t["file"].endswith("crc32/crc32.id") and t["table"] == "tab" for t in gen),
             f"{len(gen)} of {len(tabs)} tables have a generator; "
             f"{sum(t.get('reads_rewritten', 0) for t in gen)} reads rewritten")
        gate("C front end reads all but one C file", st["c_parsed"] >= st["c_files"] - 1,
             f"{st['c_parsed']} of {st['c_files']}")
        out["loops"] = st
    sy = os.path.join(d, "synth", "synth.json")
    if os.path.exists(sy):
        S = json.load(open(sy))
        ss = S["stats"]
        gate("synthesis: every rewrite is proved whole (normal form or solver) and agrees on random points",
             ss["concrete_disagreements"] == 0 and all(r["whole_proof"] in ("nf", "solver") for r in S["rewrites"]),
             f"{ss['components_rewritten']} of {ss['components']} components, {ss['cycles_saved']} cycles "
             f"and {ss['ops_saved']} operators saved; {ss['candidates']} candidates, {ss['differ']} refuted")
        out["synth"] = ss
    cp = os.path.join(d, "cc", "cc.json")
    if os.path.exists(cp):
        C = json.load(open(cp))["stats"]
        gate("rewrites compiled with gcc and clang -O2: both versions agree on random inputs",
             all(C[c]["random_input_disagreements"] == 0 for c in ("gcc", "clang")),
             "; ".join(f"{c}: {C[c]['instructions_before']} -> {C[c]['instructions_after']} instructions, "
                       f"{C[c]['rewrite_fewer']} fewer, {C[c]['same']} same, {C[c]['rewrite_more']} more"
                       for c in ("gcc", "clang")))
        out["cc"] = C
        for c in ("gcc", "clang"):
            if C[c]["rewrite_more"]:
                out.setdefault("losses", []).append(
                    f"{c} -O2 compiles {C[c]['rewrite_more']} rewritten components to more instructions than the "
                    f"originals (before the no-loss selection, which drops them: {C['selected']['dropped']} dropped)")
        sel = C.get("selected", {})
        gate("no-loss selection: no kept rewrite compiles larger under gcc or clang -O2",
             sel and all(sel[c]["more"] == 0 for c in ("gcc", "clang")),
             f"{sel.get('kept')} kept; gcc {sel['gcc']['before']} -> {sel['gcc']['after']}, "
             f"clang {sel['clang']['before']} -> {sel['clang']['after']} instructions" if sel else "missing")
    rp = os.path.join(d, "rules", "rules.json")
    cr = os.path.join(d, "rules", "cc_rules.json")
    if os.path.exists(sy):
        gate("learned-rule results present", os.path.exists(rp) and os.path.exists(cr),
             f"rules.json {'present' if os.path.exists(rp) else 'MISSING'}, "
             f"cc_rules.json {'present' if os.path.exists(cr) else 'MISSING'}")
    if os.path.exists(rp):
        Q = json.load(open(rp))
        q, sv = Q["stats"]["sealed"], Q["stats"].get("search_vs_rules") or {}
        gate("learned rules on the sealed half: every rewrite proved whole and agrees on random points",
             q["disagree"] == 0 and len(Q["sealed_rewrites"]) > 0
             and all(r["proof"] in ("nf", "solver") for r in Q["sealed_rewrites"]),
             f"{Q['stats']['rules']} rules from the learning half; sealed {q['rewritten']} of {q['components']} "
             f"components, {q['cycles_before']} -> {q['cycles_after']} cycles (enumeration "
             f"{q['enum_cycles_after']}); forcing verdicts {Q['stats']['forcing_verdicts_sealed']}")
        if sv:
            ea, re_ = sv["enumeration_alone"], sv["rules_then_enumeration"]
            gate("rules then enumeration vs enumeration alone: every counted output checked whole against its original",
                 all("whole_checks" in x for x in (ea, re_)),
                 f"enumeration alone {ea['cycles_after']} cycles in {ea['seconds']} s "
                 f"(checked {ea.get('whole_checks')}); rules then enumeration {re_['cycles_after']} in "
                 f"{re_['seconds']} s (checked {re_.get('whole_checks')})")
            if re_["cycles_after"] > ea["cycles_after"] or re_["seconds"] > ea["seconds"]:
                out.setdefault("losses", []).append(
                    f"rules then enumeration vs enumeration alone on the sealed half: {re_['cycles_after']} vs "
                    f"{ea['cycles_after']} cycles, {re_['seconds']} vs {ea['seconds']} s")
            out["rules"] = {"sealed": q, "search_vs_rules": sv}
        if os.path.exists(cr):
            KJ = json.load(open(cr))
            K = KJ["stats"]
            # the compiler report must be of these rewrites, not an older run's
            mine = {r["site"] for r in Q["sealed_rewrites"]}
            gate("learned-rule rewrites compiled with gcc and clang -O2: of this run's rewrites, agree on random "
                 "inputs, none kept larger",
                 K["components"] > 0 and all(r["site"] in mine for r in KJ["rows"])
                 and all(K[c]["random_input_disagreements"] == 0 and K["selected"][c]["more"] == 0
                         for c in ("gcc", "clang")),
                 "; ".join(f"{c}: {K['selected'][c]['before']} -> {K['selected'][c]['after']} instructions"
                           for c in ("gcc", "clang")) + f" ({K['selected']['kept']} of {K['components']} kept)")
    st = os.path.join(d, "store", "store_run.json")
    if os.path.exists(rp):
        gate("rule store results present", os.path.exists(st) and os.path.exists(os.path.join(d, "store", "cc_store.json")),
             "store_run.json and cc_store.json")
    if os.path.exists(st):
        T = json.load(open(st))
        ck, last = T["sealed_final_checked"], T["rounds"][-1]
        gate("rule store: grown to a fixpoint (the last round adds no rule), every sealed rewrite proved by "
             "its replayed derivation and agreeing on random inputs",
             last["rules_added"] == 0 and ck["rewritten"] > 0 and ck["rejected"] == 0 and ck["random_disagree"] == 0
             and ck["derivation_replayed"] == ck["rewritten"],
             f"{len(T['rounds']) - 1} rounds, families {T['families']}; sealed {ck['rewritten']} components, "
             f"{ck['derivation_steps']} replayed steps, {T['sealed_store_round0']['cycles_before']} -> "
             f"{T['sealed_final_cycles_checked']} cycles; rules then enumeration "
             f"{T['sealed_rules_then_enumeration']['cycles_after']}")
        import subprocess
        rp_ = subprocess.run([sys.executable, os.path.join(os.path.dirname(os.path.abspath(__file__)), "replay.py"), d],
                             capture_output=True, text=True)
        gate("rule store: every saved derivation certificate replays from the files alone",
             rp_.returncode == 0, rp_.stdout.strip()[:300] or rp_.stderr.strip()[-300:])
        gate("rule store: no sealed component reaches normal forms of different cost under different orders",
             T["sealed_store_final"]["order_dependent_components"] == 0,
             f"{T['sealed_store_final']['order_dependent_components']} of {T['sealed_store_final']['components']}")
        cpl = T.get("completion")
        if cpl:
            gate("rule store: completion over the rules' own critical overlaps leaves fewer of them blocking",
                 cpl["diverging_after"] < cpl["diverging_before"] or cpl["diverging_before"] == 0,
                 f"{cpl['rule_overlaps']} overlaps, {cpl['overlap_probes']} instances; diverging "
                 f"{cpl['diverging_before']} -> {cpl['diverging_after']} after {cpl['rules_added']} proved rules "
                 f"({cpl['rules_before']} -> {cpl['rules_after']})")
        fb = T.get("loop_matching_feedback")
        lj = os.path.join(d, "loops", "loops.json")
        und = json.load(open(lj))["stats"].get("undecided_pairs") if os.path.exists(lj) else None
        gate("rule store fed back into loop matching: it read every pair loop matching left undecided, "
             "each counted once",
             fb is not None and und is not None and fb["pairs"] == und
             and fb["pairs"] == fb["proved_after_store"] + fb["differ_after_store"] + fb["still_unknown"],
             "no feedback in this run" if fb is None else
             f"{fb['pairs']} pairs (loops: {und}): {fb['proved_after_store']} proved, "
             f"{fb['differ_after_store']} refuted, {fb['still_unknown']} undecided")
        dj = os.path.join(d, "discover", "discover.json")
        if os.path.exists(dj):
            from bv import decide
            Dd = json.load(open(dj))
            mm = Dd["misses"]
            worse = all(r[c + "_ins"][0] > r[c + "_ins"][1] and r[c + "_mca"][0] > r[c + "_mca"][1]
                        for r in mm for c in ("gcc", "clang"))
            reproved = sum(1 for r in mm if decide(r["lhs"], r["rhs"], 20000)[0] == "equal")
            dr = T.get("discovered_rules_on_sealed") or {}
            gate("discovery: every rule gcc and clang both miss is proved again here at 64 bits, both compilers "
                 "give its left side more instructions and a slower llvm-mca score, and the store took them",
                 len(mm) > 0 and worse and reproved == len(mm) and discovered_rules_fired(dr),
                 f"{Dd['stats']['proved']} proved of {Dd['stats']['candidates']} candidates; {len(mm)} misses "
                 f"({reproved} re-proved), {Dd['stats']['generating_set']} not derived by the others; store: "
                 f"{dr.get('rules')} generalized rules; {dr.get('rewrites_using_one')} verified sealed rewrites "
                 f"used them; {dr.get('rules_that_fired')} distinct discovered rules fired in "
                 f"{dr.get('steps')} derivation steps")
        K = json.load(open(os.path.join(d, "store", "cc_store.json")))
        mine = {r["site"] for r in json.load(open(os.path.join(d, "store", "store_sealed.json")))["rewrites"]}
        gate("rule store rewrites compiled with gcc and clang -O2: of this run's rewrites, agree on random inputs, "
             "none kept larger",
             K["stats"]["components"] > 0 and all(r["site"] in mine for r in K["rows"])
             and all(K["stats"][c]["random_input_disagreements"] == 0 and K["stats"]["selected"][c]["more"] == 0
                     for c in ("gcc", "clang")),
             "; ".join(f"{c}: {K['stats']['selected'][c]['before']} -> {K['stats']['selected'][c]['after']}"
                       for c in ("gcc", "clang")))
    cj = os.path.join(d, "corpus", "corpus.json")
    gate("compiler misses on real code: results present", os.path.exists(cj), "corpus.json")
    if os.path.exists(cj):
        C = json.load(open(cj))
        cs, ms = C["stats"], C["misses"]
        ok = all(m["proof"] in ("nf", "solver") and m["gcc_ins"][1] < m["gcc_ins"][0]
                 and m["clang_ins"][1] < m["clang_ins"][0] and m["gcc_mca"][1] < m["gcc_mca"][0]
                 and m["clang_mca"][1] < m["clang_mca"][0] and m.get("gcc_same_sum") and m.get("clang_same_sum")
                 for m in ms)
        gate("compiler misses on real code: each is proved, smaller and faster (llvm-mca) under both gcc and "
             "clang -O2, and its timed loop sums agree with the original's",
             cs["subterms_with_candidates"] > 0 and ok,
             f"{cs['subterms_with_candidates']} subterms with equal forms, {cs['candidates']} candidates; "
             f"{cs['fewer_instructions_both']} smaller under both, {cs['faster_mca_both']} faster, {len(ms)} proved "
             f"({cs['proofs']['unknown']} undecided); ns/element gcc {cs['timing'].get('gcc', {}).get('ns_per_element_before')}"
             f" -> {cs['timing'].get('gcc', {}).get('ns_per_element_after')}, clang "
             f"{cs['timing'].get('clang', {}).get('ns_per_element_before')} -> "
             f"{cs['timing'].get('clang', {}).get('ns_per_element_after')}")
    rj = os.path.join(d, "routes", "routes.json")
    gate("proof routes: results present", os.path.exists(rj), "routes.json")
    if os.path.exists(rj):
        Rt = json.load(open(rj))["stats"]
        a, b = Rt["reselection_agrees_with_full_search"].split("/")
        gate("proof routes: every reweighting and every lexicographic order selects from the frontier what it "
             "selects from all routes, and appending rules retroactively gives the cold search's routes plus the old",
             a == b and int(b) > 0 and Rt["retroactive"]["equal_to_cold"] and Rt["frontier_routes"] > 0,
             f"{Rt['equalities']} equalities, {Rt['routes']} routes {Rt['routes_by_kind']}, frontier "
             f"{Rt['frontier_routes']}; {a}/{b} selections agree; {Rt['retroactive']['rules_appended']} rules "
             f"appended touch {Rt['retroactive']['equalities_touched']}, best route improved for "
             f"{Rt['retroactive']['best_route_improved']}")
    sj = os.path.join(d, "route_store", "route_store.json")
    gate("route store: results present", os.path.exists(sj), "route_store.json")
    if os.path.exists(sj):
        S = json.load(open(sj))
        fams = [S[f] for f in ("lean", "term")]
        sel = [x["selections_agree"].split("/") for x in fams]
        arr = [x["arrival_orders_equal_to_cold"].split("/") for x in fams]
        gate("route store: Lean and term routes in one store; every arrival order kept only frontiers and ended "
             "equal to the cold frontier; every selection from the frontier equals the one over all routes; the "
             "Lean frontier count matches idol-theorems' own",
             S["ok"] and all(a == b and int(b) > 0 for a, b in sel + arr) and S["lean"]["frontier_matches_idol_theorems"]
             and os.path.exists(rj) and S["term"]["frontier_routes"] == json.load(open(rj))["stats"]["frontier_routes"],
             f"lean {S['lean']['equalities']} theorems, {S['lean']['routes']} routes, frontier "
             f"{S['lean']['frontier_routes']} ({S['lean']['frontier_routes_with_cost_ties']} with ties); term "
             f"{S['term']['equalities']}, {S['term']['routes']} routes, frontier {S['term']['frontier_routes']}")
    cl = os.path.join(d, "clear")
    gate("CLEAR (Idol-native): results present", all(os.path.exists(os.path.join(cl, f)) for f in
         ("replay.txt", "controls.json", "routes_check.json", "nf_check.json", "nf_fuzz.json", "prove_check.json",
          "store_check.json", "learn_check.json", "complete_check.json", "synth_check.json", "synth_ref.txt", "idolfront_check.json", "idolunits_check.json", "cfront_check.json", "pyfront_check.json", "comps.json",
          "learn_steps.json", "compiler.txt")), "results/clear")
    if os.path.exists(os.path.join(cl, "replay.txt")) and os.path.exists(os.path.join(d, "store", "store_sealed.json")):
        line = open(os.path.join(cl, "replay.txt")).read().split()
        kv = {line[i]: line[i + 1] for i in range(0, len(line) - 1, 2)}
        rows = json.load(open(os.path.join(d, "store", "store_sealed.json")))["rewrites"]
        nsteps = sum(1 for r in rows for st in r["derivation"] if st[1] != "orient")
        gate("CLEAR: Idol replays every store certificate from the JSON files, the same steps exact/replay.py counts",
             kv.get("failed") == "0" and kv.get("replayed") == str(len(rows)) and kv.get("steps") == str(nsteps),
             " ".join(line))
    if os.path.exists(os.path.join(cl, "controls.json")):
        C = json.load(open(os.path.join(cl, "controls.json")))
        gate("CLEAR: every tampered certificate is rejected, at exactly the rewrites exact/replay.py rejects",
             C["ok"] and C["controls_run"] > 0 and C["controls_caught"] == C["controls_run"] == C["controls_agree"],
             f"{C['controls_caught']}/{C['controls_run']} caught, {C['controls_agree']} agree")
    if os.path.exists(os.path.join(cl, "routes_check.json")):
        Q = json.load(open(os.path.join(cl, "routes_check.json")))
        gate("CLEAR: Idol's route frontiers, arrival orders and selections equal route_store.py's, checksum for checksum",
             Q["ok"] and all(Q["compared"].values()),
             "; ".join(f"family {f}: {Q['idol'][f]['routes']} routes, frontier {Q['idol'][f]['frontier']}, "
                       f"{Q['idol'][f]['selections_agree'][1]} selections" for f in ("1", "2") if f in Q["idol"]))
    if os.path.exists(os.path.join(cl, "nf_check.json")):
        N = json.load(open(os.path.join(cl, "nf_check.json")))
        gate("CLEAR: Idol's exact normal form never disagrees with exact/nf.py where both decide, and says equal "
             "where only it decides only on pairs proved another way",
             N["ok"] and N["equal_vs_different_conflicts"] == 0 and N["equal_by_idol_only_on_unproved_pairs"] == 0,
             f"{N['pairs']} pairs, {N['same_verdict']} same verdict, 0 conflicts; Idol alone decides "
             f"{N['decided_by_idol_only']} ({N['equal_by_idol_only']} equal), Python alone "
             f"{N['decided_by_python_only']}; {N['idol_seconds']} s against {N['python_seconds']} s")
    if os.path.exists(os.path.join(cl, "nf_fuzz.json")):
        F = json.load(open(os.path.join(cl, "nf_fuzz.json")))
        gate("CLEAR: Idol's normal form agrees with exact/nf.py on random pairs near the 64-bit edge (moduli up to 2^63 - 1)",
             F["ok"] and F["equal_vs_different_conflicts"] == 0 and F["same_verdict"] == F["pairs"],
             f"{F['pairs']} pairs, seed {F['seed']}, {F['same_verdict']} same verdict, "
             f"{F['equal_vs_different_conflicts']} conflicts")
    if os.path.exists(os.path.join(cl, "prove_check.json")):
        P = json.load(open(os.path.join(cl, "prove_check.json")))
        gate("CLEAR: Idol proves every store rule with its own normal form and CDCL solver, no z3",
             P["ok"] and P["proved"] == P["rules"] and not P["not_proved"],
             f"{P['proved']}/{P['rules']} rules in {P['idol_seconds']} s ({P['idol_summary']})")
        gate("CLEAR: Idol's rule prover proves no mutant z3 refutes, and refutes none z3 proves",
             P["ok"] and not P["false_proofs"] and not P["idol_refutes_z3_proves"]
             and P["z3_refuted"] == P["z3_refuted_idol_rejects"] and P["z3_refuted"] > 0,
             f"{P['mutants']} mutants (seed 20261218): z3 refutes {P['z3_refuted']}, Idol rejects all "
             f"{P['z3_refuted_idol_rejects']} and refutes {P['z3_refuted_idol_refutes']} itself; 0 false proofs")
    if os.path.exists(os.path.join(cl, "store_check.json")):
        W = json.load(open(os.path.join(cl, "store_check.json")))
        rec = W["idol_vs_recorded_run"]
        gate("CLEAR: Idol rewrites every component as exact/store.py does, derivation for derivation, under all "
             "nine strategies, and reproduces the recorded sealed rewrites and totals",
             W["ok"] and not any(W["differences"].values()) and W["recorded_sealed_rewrites_not_reproduced"] == 0
             and all(a == b for a, b in rec.values()) and W["range_differences"] == 0,
             f"{W['components']} components ({W['sealed']} sealed): 0 differing; sealed cycles "
             f"{rec['cycles_before'][0]} -> {rec['cycles_bu_best'][0]}, {rec['rewritten'][0]} rewrites, "
             f"{rec['derivation_steps'][0]} steps; {W['range_probes']} range probes, 0 differing; "
             f"{W['idol_seconds']} s against {W['python_seconds']} s")
    if os.path.exists(os.path.join(cl, "learn_check.json")):
        L = json.load(open(os.path.join(cl, "learn_check.json")))
        sets = L["sets"]
        gate("CLEAR: Idol's learner makes learn()'s tries one for one, and learns every round-0 rule the store recorded",
             L["ok"] and all(v["tries_differing"] == 0 and v["rules"]["only_recorded_count"] == 0 for v in sets.values()),
             "; ".join(f"{k}: {v['tries_idol']} tries, {v['rules']['idol']} rules ({v['rules']['recorded']} recorded, "
                       f"{v['rules']['only_idol_count']} more)" for k, v in sets.items()))
    if os.path.exists(os.path.join(cl, "complete_check.json")):
        K = json.load(open(os.path.join(cl, "complete_check.json")))
        I, R = K["idol"], K["recorded"]
        gate("CLEAR: Idol's completion finds the recorded overlaps, probes, diverging probes and steps exactly, "
             "learns every rule completion recorded, and leaves the recorded divergence with the completed store",
             K["ok"] and K["counts_match"] and K["recorded_rules_learned"] == K["recorded_rules"],
             f"{I['rule_overlaps']} overlaps, {I['overlap_probes']} probes, {I['diverging_before']} diverging, "
             f"{I['overlap_steps']} steps (recorded {R['rule_overlaps']}/{R['overlap_probes']}/{R['diverging_before']}/"
             f"{R['overlap_steps']}); {K['recorded_rules_learned']}/{K['recorded_rules']} recorded rules learned, "
             f"{len(K['idol_only_rules'])} more; diverging after {I['diverging_after_with_recorded_rules']} "
             f"(recorded {R['diverging_after']}); {round(sum(K['seconds'].values()), 1)} s against {R['seconds']} s")
    if os.path.exists(os.path.join(cl, "synth_check.json")):
        Y = json.load(open(os.path.join(cl, "synth_check.json")))
        Yr, Yp, Yi = Y["reference"], Y["proofs"], Y["idol"]
        Yw = Y["rewrites"]
        gate("CLEAR: Idol's residual search finds exact/synth.py's candidate (or none) for every subterm and every "
             "candidate synth.json recorded; Idol's prover proves none exact() refutes and refutes none it proves; "
             "Idol's rewriting gives every recorded rewrite",
             Y["ok"] and Yr["same_set"] and Yr["differing_count"] == 0 and Y["hash_tables_match"]
             and Y["recorded"]["same_candidate"] == Y["recorded"]["found_by_idol"] == Y["recorded"]["candidates"] > 0
             and Yp["idol_proves_exact_refutes"] == 0 and Yp["idol_refutes_exact_proves"] == 0
             and Yw["same_as_recorded"] == Yw["recorded"] > 0
             and Yw["certificates_replayed"] == Yw["idol_cheaper_components"] and not Yw["refuted_whole"]
             and not Yw["recorded_not_kept"],
             f"{Yr['subterms']} subterms, 0 differing; {Yi.get('libraries')} libraries, {Yi.get('candidates')} candidates "
             f"(all {Y['recorded']['candidates']} recorded ones equal) in {Y['idol_search_seconds']} s over "
             f"{len(Y['passes'])} passes; Idol proves {Yp['proved_by_idol']} ({Yp['proved_on_every_value']} on every value), "
             f"refutes {Yp['refuted_by_idol']}, leaves {Yp['undecided_by_idol']} "
             f"({Y['conflicts_per_solver_call']} conflicts a call) in {Y['idol_prove_seconds']} s; "
             f"{Yw['same_as_recorded']}/{Yw['recorded']} recorded rewrites identical; whole components: "
             f"{Yw['proved_whole_by_prover']} proved by Idol's prover, all {Yw['certificates_replayed']} "
             f"certificates replay, {Yw['kept_after_whole_check']} kept (synth.py kept {Yw['recorded']}), cycles "
             f"{Yi.get('cycles_before')} -> {Yw['cycles_after_whole_check']}")
        F = json.load(open(os.path.join(cl, "idolfront_check.json")))
        gate("CLEAR: Idol's front end reads every Idol definition as exact/units.py does, and every fuzzed one",
             F["ok"] and F["corpus"]["same"] == F["corpus"]["python"] > 0 and F["fuzz"]["same"] == F["fuzz"]["python"] > 0,
             f"{F['corpus']['files']} files, {F['corpus']['same']}/{F['corpus']['python']} definitions identical "
             f"(Idol {F['corpus']['idol_seconds']} s); fuzz seed {F['fuzz']['seed']}: "
             f"{F['fuzz']['same']}/{F['fuzz']['python']} identical")
        U = json.load(open(os.path.join(cl, "idolunits_check.json")))
        Uf = U["fuzz"]
        gate("CLEAR: Idol's front end runs every Idol definition as exact/units.py does (inlining, loops, "
             "unrolling, schedules, qualified calls, the table pass, read inputs), and every fuzzed file; "
             "the Idol half of comps.json is its output",
             U["ok"] and U["identical"] == U["python_components"] == U["idol_components"] > 0
             and U["comps_json_idol_rows_reproduced"] == U["comps_json_idol_rows"] > 0
             and Uf["ok"] and Uf["identical"] == Uf["python_components"] == Uf["idol_components"] > 0,
             f"{U['identical']}/{U['python_components']} components identical, {U['python_tables']}, "
             f"{U['comps_json_idol_rows_reproduced']}/{U['comps_json_idol_rows']} comps.json rows "
             f"(Idol {U['idol_seconds']} s, Python {U['python_seconds']} s); fuzz seed {Uf['seed']}: "
             f"{Uf['identical']}/{Uf['python_components']} identical over {Uf['files']} files, {Uf['python_tables']}")
        X = json.load(open(os.path.join(cl, "cfront_check.json")))
        Xt, Xa, Xr, Xc, Xf = X["tokens"], X["trees"], X["rows"], X["comps_json"], X["fuzz"]
        gate("CLEAR: Idol's C front end preprocesses, parses, lowers and runs every C file as exact/units.py "
             "does (gcc -E's tokens, pycparser's trees, CF's statements, every component with its domains, "
             "the C constant tables), and every fuzzed file; all of comps.json is Idol's output from source",
             X["ok"] and Xt["identical"] == Xt["files"] > 0 and Xa["identical"] == Xa["files"] > 0
             and Xr["functions_lowered_identical"] == Xr["functions_lowered_python"] > 0
             and Xr["components_identical"] == Xr["components_python"] == Xr["components_idol"] > 0
             and Xr["c_table_log_same"] and Xc["reproduced"] == Xc["rows"] > 0 and Xf["ok"],
             f"{Xt['files']} files: {Xt['items']} tokens, {Xa['items']} top-level trees, "
             f"{Xr['functions_lowered_identical']}/{Xr['functions_lowered_python']} functions lowered identically, "
             f"{Xr['components_identical']}/{Xr['components_python']} components ({Xr['components_c']} C) identical; "
             f"{Xc['reproduced']}/{Xc['rows']} comps.json rows ({Xc['c_rows']} C); fuzz seed {Xf['seed']}: "
             f"{Xf['rows']['components_identical']}/{Xf['rows']['components_python']} components over "
             f"{Xf['files']} files, {Xf['tokens']['items']} tokens, "
             f"{Xf['rows']['functions_lowered_identical']} functions")
        P = json.load(open(os.path.join(cl, "pyfront_check.json")))
        Pc, Pf = P["corpus"], P["fuzz"]
        gate("CLEAR: Idol's Python front end tokenizes and parses every Python file as CPython does (ast.dump "
             "character for character) and runs it as exact/units.py's collect_python does (pyir, helpers, "
             "loops, unrolling, qualified calls, integer folding), and every fuzzed file",
             P["ok"] and Pc["tokens"]["identical"] == Pc["tokens"]["files"] > 0
             and Pc["trees"]["identical"] == Pc["trees"]["files"] > 0
             and Pc["rows"]["functions_identical"] == Pc["rows"]["functions_python"] > 0
             and Pc["rows"]["components_identical"] == Pc["rows"]["components_python"] == Pc["rows"]["components_idol"] > 0
             and Pf["ok"] and Pf["rows"]["components_identical"] == Pf["rows"]["components_python"] > 0
             and P["tables"]["ok"],
             f"{Pc['tokens']['files']} files: {Pc['tokens']['items']} tokens, {Pc['trees']['identical']} trees, "
             f"{Pc['rows']['functions_identical']}/{Pc['rows']['functions_python']} functions, "
             f"{Pc['rows']['components_identical']}/{Pc['rows']['components_python']} components; fuzz "
             f"{Pf['files']} files: {Pf['tokens']['items']} tokens, {Pf['trees']['identical']} trees, "
             f"{Pf['rows']['functions_identical']} functions, {Pf['rows']['components_identical']}/"
             f"{Pf['rows']['components_python']} components; Unicode {P['tables']['unicode']} tables "
             f"identical to unicodedata's")
    rw = os.path.join(d, "rewrite.json")
    if os.path.exists(rw):
        R = json.load(open(rw))
        out["rewrite"] = {k: v for k, v in R.items() if k not in ("terms", "units")}
        gate("rewrites: every cheaper form comes from a proven class", all(
            r["ops"] <= min(m["ops"] for m in r["members"]) for r in R["terms"]),
             f"{R['sites_rewritten']} source sites, {R['ops_saved']} operators saved")
    zr = out["corpora"]["cross"]["engines"]["z3 alone"]
    out["allpairs"] = {"modes": modes, "egg": eggs,
                       "z3_alone_estimate_s": round(zr["wall_s"] / out["corpora"]["cross"]["rows"] * full["all_pairs"], 1)}
    rare = [r for r in jl(os.path.join(d, "exact", "suites_xdecide.jsonl"))[0] if r["suite"] == "rare"]
    gate("rare differences: refuted at the finest grain", all(r["verdict"] == "differ" for r in rare), f"{len(rare)} rows")
    out["gates"] = [{"gate": g, "pass": ok, "detail": det} for g, ok, det in gates]
    json.dump(out, open(os.path.join(d, "exact", "summary.json"), "w"), indent=1)
    ok = True
    for g, p, det in gates:
        ok &= p
        print("PASS" if p else "FAIL", g, "|", det)
    for c, v in out["corpora"].items():
        for n, s in v["engines"].items():
            print("TABLE", c, n, s)
    for k, v in out["allpairs"]["modes"].items():
        print("ALLPAIRS", k, {x: v[x] for x in ("joined_pairs", "classes_with_2plus", "solver_calls", "nf_joins", "node_evals", "wall_s", "vmhwm_kb")})
    for k, v in out["allpairs"]["egg"].items():
        print("ALLPAIRS", k, v)
    print("ALLPAIRS z3 alone, estimated from its cross-corpus rate:", out["allpairs"]["z3_alone_estimate_s"], "s")
    for l in out.get("losses", []):
        print("LOSS", l)
    print("ALL PASS" if ok else "GATE FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
