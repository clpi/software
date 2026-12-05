"""Discover contextual-refinement certificates in the shared-state model.

The model is software-is-composable's (pinned at PR #9, 2961b7f): Boolean
shared memory of v bits, two actors with local program counters, a
scheduler that runs one enabled actor's instruction at a time, and
instructions halt, jump, branch, write and atomicTestWrite. This module
mirrors its semantics (`execute`) exactly.

The question: does replacing program `old` by `new` keep every reachable
configuration, in every context (every partner program of any size, every
set of common roots, every scheduler choice, every observer)? The set of
contexts is infinite. The answer is forced, without visiting any context,
by a local simulation: every step `new` takes from (pc, memory) is matched
by a path `old` takes from the same (pc, memory) to the same endpoint. The
pinned theorems (`reach_refinement`, `common_observer_joint_refinement`)
lift that to every context.

Discovery, per program counter, in order:
1. The forcing rules (forcing.py, the contract of idol-lib
   metamath/contract.md): each rule is a schema over the pair of
   instructions at pc, with side conditions checked against the old
   program. A forced rule is a lemma proved once in Lean for every memory
   width, guard and target (`Composition/Rules.lean`).
2. Otherwise the old program's own run from (pc, memory), for each of the
   2^v memories. The old local machine is deterministic, so this is a
   decision, not a search, and the per-pc check is proved sound once in
   Lean (`checkPc_sound`) and run by the kernel.
3. A pc where neither holds has no certificate. The engine then looks for
   a refuting context among a fixed family of partners: a configuration
   the new network reaches and the old one does not, both facts checked by
   the kernel. Otherwise the verdict is UNKNOWN.

Usage: python3 discover.py OUT_DIR    # runs the PR #9 example, the
held-out workload, the cold/reuse comparison and the append/retract replay,
and writes Lean files for every certificate and refutation.
"""

import hashlib
import json
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "saturation", "exact"))
from forcing import FORCED, Schema  # noqa: E402

# ---------------------------------------------------------------- semantics


def ev(g, mem):
    k = g[0]
    if k == "const":
        return g[1]
    if k == "read":
        return bool(mem >> g[1] & 1)
    if k == "neg":
        return not ev(g[1], mem)
    if k == "conj":
        return ev(g[1], mem) and ev(g[2], mem)
    return ev(g[1], mem) or ev(g[2], mem)


def wbit(mem, a, val):
    return mem | (1 << a) if val else mem & ~(1 << a)


def execute(ins, mem):
    k = ins[0]
    if k == "halt":
        return None
    if k == "jump":
        return ins[1], mem
    if k == "branch":
        return (ins[2] if ev(ins[1], mem) else ins[3]), mem
    if k == "write":
        return ins[3], wbit(mem, ins[1], ev(ins[2], mem))
    # atomicTestWrite guard address value yes no
    if ev(ins[1], mem):
        return ins[4], wbit(mem, ins[2], ev(ins[3], mem))
    return ins[5], mem


def path_to(old, pc, mem, goal, fuel):
    """Whether the old program's run from (pc, mem) reaches goal within fuel
    steps (the run is unique: the local machine is deterministic), and the
    pcs that run read either way."""
    s, seen = (pc, mem), [pc]
    for _ in range(fuel + 1):
        if s == goal:
            return True, seen
        r = execute(old[s[0]], s[1])
        if r is None:
            return False, seen
        s = r
        seen.append(s[0])
    return False, seen


# ---------------------------------------------------------------- forcing rules

def _ins(t):
    """An instruction as a pattern-friendly tree (guards are leaves)."""
    return t


RULES = [
    # name, schema pattern over ("site", new instruction, old instruction),
    # side condition on the old program, Lean lemma
    ("same", ("site", "?i", "?i"), None, "pc_same"),
    ("halt", ("site", ("halt",), "?o"), None, "pc_halt"),
    ("fuse", ("site", ("atw", "?g", "?a", "?val", "?yes", "?no"), ("branch", "?g", "?pend", "?no")),
     lambda b, old: old[b["?pend"]] == ("write", b["?a"], b["?val"], b["?yes"]) or "pending is not that write",
     "pc_fuse"),
    ("thread", ("site", ("jump", "?t"), ("jump", "?m")),
     lambda b, old: old[b["?m"]] == ("jump", b["?t"]) or "middle is not a jump to the target",
     "pc_thread"),
    ("constbranch", ("site", ("jump", "?y"), ("branch", ("const", True), "?y", "?n")), None, "pc_constbranch"),
]

SCHEMAS = []
for name, pat, side, lemma in RULES:
    needs = sorted({x for x in json.dumps(pat).replace('"', " ").split() if x.startswith("?")})
    SCHEMAS.append((name, Schema(name, pat, needs=[n.strip(",[]") for n in needs],
                                 side=(lambda s: (lambda b, ctx: True) if s is None else s)(side)), lemma))


def certify_pc(new, old, pc, v, use_rules=True, learned=None):
    """One pc: (how, detail, reads). how is a rule name, 'run', or None."""
    if learned:
        import learn as L
        for r in learned:
            b = L.apply_rule(r, new, old, pc)
            if b is not None:
                pcs = {b[h] for h, (role, _) in zip(r["holes"], r["sample"]) if role == "pc" and h in b}
                return "learned:" + r["name"], b, {pc} | pcs
    if use_rules:
        inst = ("site", new[pc], old[pc])
        for name, sc, lemma in SCHEMAS:
            verdict, b = sc.use(inst, old)
            if verdict == FORCED:
                reads = {pc} | ({b["?pend"]} if "?pend" in b else set()) | ({b["?m"]} if "?m" in b else set())
                return name, b, reads
    p = len(old)
    reads = {pc}
    fuel = p * (1 << v)
    for mem in range(1 << v):
        r = execute(new[pc], mem)
        if r is None:
            continue
        found, seen = path_to(old, pc, mem, r, fuel)
        reads |= set(seen)
        if not found:
            return None, {"memory": mem, "new_step": r}, reads
    return "run", None, reads


def certify(new, old, v, use_rules=True, learned=None):
    out = []
    for pc in range(len(new)):
        out.append(certify_pc(new, old, pc, v, use_rules, learned))
    ok = all(c[0] is not None for c in out)
    return ok, out


# ---------------------------------------------------------------- contexts

def reach(left, right, v, roots=((0, 0, 0),), el=True, er=True):
    seen, todo = set(roots), list(roots)
    while todo:
        s = todo.pop()
        lp, rp, m = s
        nxt = []
        if el:
            r = execute(left[lp], m)
            if r:
                nxt.append((r[0], rp, r[1]))
        if er:
            r = execute(right[rp], m)
            if r:
                nxt.append((lp, r[0], r[1]))
        for t in nxt:
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return seen


def trace_to(left, right, v, goal, root=(0, 0, 0)):
    prev, todo = {root: None}, [root]
    while todo:
        s = todo.pop(0)
        if s == goal:
            out = []
            while s is not None:
                out.append(s)
                s = prev[s]
            return out[::-1]
        lp, rp, m = s
        for side in (0, 1):
            prog, pc = (left, lp) if side == 0 else (right, rp)
            r = execute(prog[pc], m)
            if r:
                t = (r[0], rp, r[1]) if side == 0 else (lp, r[0], r[1])
                if t not in prev:
                    prev[t] = s
                    todo.append(t)
    return None


def partners(new, old, v):
    """The fixed family of partner programs tried for a refutation."""
    fam = [("new", new), ("old", old)]
    for a in range(v):
        fam.append((f"setbit{a}", [("write", a, ("const", True), 0)]))
        fam.append((f"clearbit{a}", [("write", a, ("const", False), 0)]))
        fam.append((f"flip{a}", [("write", a, ("neg", ("read", a)), 0)]))
    return fam


def collision(s):
    """PR #9's observer: both actors in their critical section (pc 2)."""
    return ["collision"] if s[0] == 2 and s[1] == 2 else []


def refute(new, old, v, observe=None):
    """A partner and a configuration (or, with an observer, an observation)
    that new reaches with it and old does not, or None."""
    for name, part in partners(new, old, v):
        rn, ro = reach(new, part, v), reach(old, part, v)
        if observe is None:
            extra = sorted(rn - ro)
            if extra:
                s = extra[0]
                return {"partner": name, "program": part, "config": s, "trace": trace_to(new, part, v, s)}
        else:
            on = {o for s in rn for o in observe(s)}
            oo = {o for s in ro for o in observe(s)}
            for o in sorted(on - oo):
                s = min(x for x in rn if o in observe(x))
                return {"partner": name, "program": part, "config": s, "observation": o,
                        "trace": trace_to(new, part, v, s)}
    return None


def decide(new, old, v, use_rules=True, observe=None, learned=None):
    ok, cert = certify(new, old, v, use_rules, learned)
    if ok:
        return "refines", cert, None
    ref = refute(new, old, v, observe)
    return ("refuted" if ref else "UNKNOWN"), cert, ref


# ---------------------------------------------------------------- Lean

def lguard(g):
    k = g[0]
    if k == "const":
        return f"(.constant {'true' if g[1] else 'false'})"
    if k == "read":
        return f"(.read {g[1]})"
    if k == "neg":
        return f"(.neg {lguard(g[1])})"
    return f"(.{'conj' if k == 'conj' else 'disj'} {lguard(g[1])} {lguard(g[2])})"


def lins(i):
    k = i[0]
    if k == "halt":
        return ".halt"
    if k == "jump":
        return f"(.jump {i[1]})"
    if k == "branch":
        return f"(.branch {lguard(i[1])} {i[2]} {i[3]})"
    if k == "write":
        return f"(.write {i[1]} {lguard(i[2])} {i[3]})"
    return f"(.atomicTestWrite {lguard(i[1])} {i[2]} {lguard(i[3])} {i[4]} {i[5]})"


def lprog(name, prog, v):
    p = len(prog)
    arms = "\n".join(f"  | ⟨{i}, _⟩ => {lins(x)}" for i, x in enumerate(prog))
    return (f"def {name} : Program {v} {p} := fun pc => match pc with\n{arms}\n"
            f"  | ⟨n + {p}, h⟩ => absurd h (by omega)\n")


LEARNED = {}


def lpc_proof(new_n, old_n, pc, how, b, fuel=0):
    if how and how.startswith("learned:"):
        import learn as L
        return L.lean_use(LEARNED[how[8:]], b)
    if how == "same":
        return "pc_same _ _ _ rfl"
    if how == "halt":
        return "pc_halt _ _ _ rfl"
    if how == "fuse":
        return f"pc_fuse _ _ _ {b['?pend']} _ _ _ _ _ rfl rfl rfl"
    if how == "thread":
        return f"pc_thread _ _ _ {b['?m']} _ rfl rfl rfl"
    if how == "constbranch":
        return "pc_constbranch _ _ _ _ _ rfl rfl"
    return f"checkPc_sound _ _ _ {fuel} (by decide)"


def lean_pair(tag, new, old, v, cert):
    p = len(new)
    out = [lprog(f"new_{tag}", new, v), lprog(f"old_{tag}", old, v)]
    arms = "\n".join(f"    | ⟨{pc}, _⟩ => (show PcSim new_{tag} old_{tag} ⟨{pc}, by decide⟩ from "
                     f"{lpc_proof(f'new_{tag}', f'old_{tag}', pc, how, b, p * (1 << v))})"
                     for pc, (how, b, _) in enumerate(cert)) + f"\n    | ⟨n + {p}, h⟩ => absurd h (by omega)"
    out.append(f"""theorem sim_{tag} : LocalSimulation new_{tag} old_{tag} :=
  sim_of_pcs _ _ (fun pc => match pc with
{arms})

/-- In every context: any partner, any roots, any scheduler flags. -/
theorem ctx_{tag} {{r : Nat}} (right : Program {v} r) (roots : List (Config {v} {p} r)) (el er : Bool)
    {{s : Config {v} {p} r}} (h : Reach (⟨new_{tag}, right, roots, el, er⟩ : Network {v} {p} r) s) :
    Reach (⟨old_{tag}, right, roots, el, er⟩ : Network {v} {p} r) s :=
  reach_refinement ⟨new_{tag}, right, roots, el, er⟩ ⟨old_{tag}, right, roots, el, er⟩ sim_{tag}
    (LocalSimulation.refl _) (fun _ h => h) (fun h => h) (fun h => h) h
""")
    return "\n".join(out)


def lconfig(s, v):
    return f"(⟨{s[0]}, {s[1]}, {s[2]}⟩ : Config {v} _ _)"


def lean_refutation(tag, new, old, v, ref):
    """Kernel-checked refutation in the found context: a trace of the new
    network to the configuration (or observation), and the old network's
    reachable set, checked closed under steps, without it."""
    p = len(new)
    part = ref["program"]
    pr = len(part)
    out = [lprog(f"new_{tag}", new, v), lprog(f"old_{tag}", old, v), lprog(f"part_{tag}", part, v)]
    tr = ", ".join(f"⟨{s[0]}, {s[1]}, {s[2]}⟩" for s in ref["trace"])
    R = ", ".join(f"⟨{s[0]}, {s[1]}, {s[2]}⟩" for s in sorted(reach(old, part, v)))
    s = ref["config"]
    out.append(f"""def netN_{tag} : Network {v} {p} {pr} := ⟨new_{tag}, part_{tag}, [⟨0, 0, 0⟩], true, true⟩
def netO_{tag} : Network {v} {p} {pr} := ⟨old_{tag}, part_{tag}, [⟨0, 0, 0⟩], true, true⟩
def reachO_{tag} : List (Config {v} {p} {pr}) := [{R}]
""")
    if ref.get("observation"):
        o = ref["observation"]
        out.append(f"""/-- With this partner the new network makes an observation the old one
    never makes, under the same observer. -/
theorem refuted_{tag} :
    OperationalBridge.Emits netN_{tag} OperationalExamples.observe .{o} ∧
      ¬ OperationalBridge.Emits netO_{tag} OperationalExamples.observe .{o} :=
  ⟨emits_of_trace _ _ _ [{tr}] (by decide),
   not_emits_of_check _ _ _ reachO_{tag} (by decide)⟩
""")
    else:
        out.append(f"""/-- With this partner the new network reaches a configuration the old one
    never does. -/
theorem refuted_{tag} :
    Reach netN_{tag} (⟨{s[0]}, {s[1]}, {s[2]}⟩ : Config {v} {p} {pr}) ∧
      ¬ Reach netO_{tag} (⟨{s[0]}, {s[1]}, {s[2]}⟩ : Config {v} {p} {pr}) :=
  ⟨reach_of_trace netN_{tag} [{tr}] _ (by decide),
   unreach_of_check netO_{tag} reachO_{tag} _ (by decide)⟩
""")
    return "\n".join(out)


# ---------------------------------------------------------------- workloads

def rguard(rng, v, depth=0):
    r = rng.random()
    if depth > 1 or r < 0.5:
        return ("read", rng.randrange(v)) if rng.random() < 0.85 else ("const", rng.random() < 0.5)
    if r < 0.7:
        return ("neg", rguard(rng, v, depth + 1))
    return (rng.choice(["conj", "disj"]), rguard(rng, v, depth + 1), rguard(rng, v, depth + 1))


def rprog(rng, v, p):
    prog = []
    for pc in range(p):
        k = rng.random()
        if k < 0.08:
            prog.append(("halt",))
        elif k < 0.3:
            prog.append(("jump", rng.randrange(p)))
        elif k < 0.6:
            prog.append(("branch", rguard(rng, v), rng.randrange(p), rng.randrange(p)))
        else:
            prog.append(("write", rng.randrange(v), rguard(rng, v), rng.randrange(p)))
    return prog


def transform(rng, old, v):
    """A new program from old: refining edits (fuse, thread, constant
    branch, identity), or a mutation that may break refinement."""
    new = list(old)
    p = len(old)
    kinds = []
    for pc in range(p):
        i = old[pc]
        r = rng.random()
        if i[0] == "branch" and old[i[2]][0] == "write" and r < 0.6:
            w = old[i[2]]
            new[pc] = ("atw", i[1], w[1], w[2], w[3], i[3])
            kinds.append("fuse")
        elif i[0] == "jump" and old[i[1]][0] == "jump" and r < 0.6:
            new[pc] = ("jump", old[i[1]][1])
            kinds.append("thread")
        elif i[0] == "branch" and i[1] == ("const", True) and r < 0.6:
            new[pc] = ("jump", i[2])
            kinds.append("constbranch")
        elif i[0] == "jump" and r < 0.15:
            # two jumps ahead: a run, but no rule
            m = old[i[1]]
            if m[0] == "jump" and old[m[1]][0] == "jump":
                new[pc] = ("jump", old[m[1]][1])
                kinds.append("thread2")
    if rng.random() < 0.35:
        pc = rng.randrange(p)
        i = new[pc]
        if i[0] == "write":
            new[pc] = ("write", i[1], ("neg", i[2]), i[3])
        elif i[0] == "branch":
            new[pc] = ("branch", i[1], i[3], i[2])
        elif i[0] == "jump":
            new[pc] = ("jump", (i[1] + 1) % p)
        else:
            new[pc] = ("write", 0, ("const", True), 0)
        kinds.append("mutation")
    return new, kinds


def workload(n, seed=7):
    rng = random.Random(seed)
    out = []
    for k in range(n):
        v = rng.choice([1, 2, 3])
        p = rng.randint(3, 8)
        old = rprog(rng, v, p)
        # plant fusable and threadable pieces so the rules have work
        for _ in range(rng.randint(0, 2)):
            a = rng.randrange(p)
            b = rng.randrange(p)
            if a != b:
                old[a] = ("branch", rguard(rng, v), b, rng.randrange(p))
                old[b] = ("write", rng.randrange(v), rguard(rng, v), rng.randrange(p))
        new, kinds = transform(rng, old, v)
        tag = f"w{k}"
        out.append({"tag": tag, "v": v, "old": old, "new": new, "kinds": kinds,
                    "sealed": hashlib.sha256(tag.encode()).digest()[0] & 1 == 1})
    return out


# ---------------------------------------------------------------- example

NONATOMIC = [("branch", ("neg", ("read", 0)), 1, 0), ("write", 0, ("const", True), 2), ("write", 0, ("const", False), 0)]
ATOMIC = [("atw", ("neg", ("read", 0)), 0, ("const", True), 2, 0), ("halt",), ("write", 0, ("const", False), 0)]


def main():
    out = sys.argv[1]
    os.makedirs(out, exist_ok=True)
    res = {}
    lean = []
    # 1. the PR #9 pair, both directions
    v1, c1, r1 = decide(ATOMIC, NONATOMIC, 1)
    v2, c2, r2 = decide(NONATOMIC, ATOMIC, 1, observe=collision)
    res["pr9"] = {"atomic_to_nonatomic": v1, "by": [c[0] for c in c1],
                  "nonatomic_to_atomic": v2, "failing_pc": [i for i, c in enumerate(c2) if c[0] is None],
                  "refutation": r2 and {k: r2.get(k) for k in ("partner", "config", "observation", "trace")}}
    lean.append(lean_pair("pr9", ATOMIC, NONATOMIC, 1, c1))
    if r2:
        lean.append(lean_refutation("pr9rev", NONATOMIC, ATOMIC, 1, r2))
    # 2. workload: learn rules from the learning half with no rules at all,
    # then cold (runs only) vs hand rules vs learned rules vs contextual search
    W = workload(int(os.environ.get("PAIRS", "400")))
    import learn as L
    t0 = time.perf_counter()
    learned, nshapes, ntried = L.learn([w for w in W if not w["sealed"]], out)
    learn_s = time.perf_counter() - t0
    for r in learned:
        LEARNED[r["name"]] = r
    res["learning"] = {"shapes": nshapes, "lemmas_tried": ntried, "lemmas_proved": len(learned),
                       "seconds": round(learn_s, 1),
                       "rules": [{"name": r["name"], "instances": r["instances"], "new": r["key"][0],
                                  "old_path": list(r["key"][1]), "literal": r["roles"]} for r in learned]}
    with open(os.path.join(out, "Learned.lean"), "w") as f:
        f.write("import Composition.Rules\n\nnamespace Composition.Learned\n\n"
                "open SoftwareIsComposable SharedStatePrograms OperationalSimulation Composition.Rules\n\n")
        f.write("\n".join(r["lean"] for r in learned))
        f.write("\nend Composition.Learned\n")
    # PR #9 with learned rules only: learned on other programs, never on these
    v3, c3, _ = decide(ATOMIC, NONATOMIC, 1, use_rules=False, learned=learned)
    res["pr9"]["learned_rules_only"] = {"verdict": v3, "by": [c[0] for c in c3]}
    lean.append(lean_pair("pr9learned", ATOMIC, NONATOMIC, 1, c3))
    stats = {h: {"pairs": 0, "refines": 0, "refuted": 0, "UNKNOWN": 0, "pcs": 0, "pcs_by_rule": 0,
                 "pcs_by_run": 0, "cold_s": 0.0, "reuse_s": 0.0, "search_s": 0.0, "search_contexts": 0,
                 "disagree": 0, "claims_contradicted_by_search": 0}
             for h in ("learning", "sealed")}
    rules_used = {}
    for w in W:
        st = stats["sealed" if w["sealed"] else "learning"]
        st["pairs"] += 1
        t0 = time.perf_counter()
        vc, cc, rc = decide(w["new"], w["old"], w["v"], use_rules=False)
        t1 = time.perf_counter()
        vr, cr, rr = decide(w["new"], w["old"], w["v"], use_rules=True)
        t2 = time.perf_counter()
        vl, cl, _ = decide(w["new"], w["old"], w["v"], use_rules=False, learned=learned)
        st["learned_s"] = st.get("learned_s", 0.0) + time.perf_counter() - t2
        st["disagree_learned"] = st.get("disagree_learned", 0) + (vl != vr)
        st["pcs_by_learned"] = st.get("pcs_by_learned", 0) + sum(1 for c in cl if c[0] and c[0].startswith("learned:"))
        st["cold_s"] += t1 - t0
        st["reuse_s"] += t2 - t1
        st[vr] += 1
        st["disagree"] += vc != vr
        st["pcs"] += len(cr)
        for how, _, _ in cr:
            if how in ("run", None):
                st["pcs_by_run"] += how == "run"
            else:
                st["pcs_by_rule"] += 1
                rules_used[how] = rules_used.get(how, 0) + 1
        # the search the certificate replaces: explore both networks in each
        # partner context of the family (it covers only those contexts)
        t3 = time.perf_counter()
        bad = False
        for name, part in partners(w["new"], w["old"], w["v"]):
            rn, ro = reach(w["new"], part, w["v"]), reach(w["old"], part, w["v"])
            st["search_contexts"] += 1
            bad |= not rn <= ro
        st["search_s"] += time.perf_counter() - t3
        st["claims_contradicted_by_search"] += (vr == "refines" and bad)
        w["verdict"], w["cert"], w["ref"] = vr, cr, rr
        if w["sealed"] and vr == "refines":
            lean.append(lean_pair(w["tag"], w["new"], w["old"], w["v"], cr))
        if w["sealed"] and vl == "refines":
            lean.append(lean_pair(w["tag"] + "l", w["new"], w["old"], w["v"], cl))
        if w["sealed"] and vr == "refuted":
            lean.append(lean_refutation(w["tag"], w["new"], w["old"], w["v"], rr))
    for st in stats.values():
        for k in ("cold_s", "reuse_s", "search_s", "learned_s"):
            st[k] = round(st[k], 4)
    res["workload"] = stats
    res["rules_used"] = rules_used
    # 3. append/retract replay on one long edit log
    res["replay"] = replay(W)
    if os.environ.get("SCALING", "1") == "1":
        res["scaling"] = scaling(out)
    json.dump(res, open(os.path.join(out, "discover.json"), "w"), indent=1, default=list)
    with open(os.path.join(out, "Certificates.lean"), "w") as f:
        f.write("import Composition.Rules\nimport Composition.Learned\n\nnamespace Composition.Certificates\n\n"
                "open SoftwareIsComposable SharedStatePrograms OperationalSimulation Composition.Rules "
                "Composition.Learned\n\n"
                "set_option maxRecDepth 100000\n\n")
        f.write("\n".join(lean))
        f.write("\nend Composition.Certificates\n")
    print(json.dumps(res, indent=1, default=list))


def scaling(out, widths=(1, 2, 4, 6, 8, 10, 12, 14, 16)):
    """Cold against reuse as the memory widens. The pair is PR #9's acquire
    on bit 0 with v - 1 extra bits each set by its own write, so the
    programs grow by one pc per bit and the memory by a factor of two.
    Discovery cold runs the old program from every memory at every pc;
    reuse checks each rule's premises once per pc. The Lean side compares
    the rule certificate with the kernel running checkPc at every pc. The
    search the certificate replaces explores the pair with itself as the
    partner (one context of infinitely many)."""
    import subprocess
    rows = []
    for v in widths:
        old = [("branch", ("neg", ("read", 0)), 1, 0), ("write", 0, ("const", True), 2)]
        new = [("atw", ("neg", ("read", 0)), 0, ("const", True), 2, 0), ("halt",)]
        for a in range(1, v):
            w = ("write", a, ("neg", ("read", a)), len(old) + 1)
            old.append(w)
            new.append(w)
        rel = ("write", 0, ("const", False), 0)
        old.append(rel)
        new.append(rel)
        p = len(old)
        row = {"v": v, "pcs": p, "memories": 1 << v}
        t0 = time.perf_counter()
        ok_cold, cold = certify(new, old, v, use_rules=False)
        row["cold_s"] = round(time.perf_counter() - t0, 5)
        t1 = time.perf_counter()
        ok_reuse, reuse = certify(new, old, v, use_rules=True)
        row["reuse_s"] = round(time.perf_counter() - t1, 5)
        row["both_certify"] = ok_cold and ok_reuse
        row["reuse_by"] = sorted({c[0] for c in reuse})
        if v <= 12:
            t2 = time.perf_counter()
            n = len(reach(new, new, v))
            row["search_one_context_s"] = round(time.perf_counter() - t2, 4)
            row["search_states"] = n
        for name, cert in (("rules", reuse), ("checkpc", cold)):
            f = os.path.join(out, f"Scale_{name}_{v}.lean")
            with open(f, "w") as fh:
                fh.write("import Composition.Rules\n\nnamespace Composition.Scale\n\n"
                         "open SoftwareIsComposable SharedStatePrograms OperationalSimulation Composition.Rules\n\n"
                         "set_option maxRecDepth 100000\n\n")
                fh.write(lean_pair(f"s{v}", new, old, v, cert))
                fh.write("\nend Composition.Scale\n")
            if name == "checkpc" and v > 10:
                row["lean_checkpc_s"] = "not run: the kernel enumerates every memory at every pc"
                continue
            t3 = time.perf_counter()
            r = subprocess.run(["lake", "env", "lean", f], cwd=HERE, capture_output=True, text=True,
                               timeout=1800)
            row[f"lean_{name}_s"] = round(time.perf_counter() - t3, 2) if r.returncode == 0 else \
                "failed: " + (r.stdout + r.stderr)[:200]
        rows.append(row)
        print(json.dumps(row))
    return rows


def replay(W, steps=600, seed=11):
    """An append-only edit log over the sealed pairs: each entry appends a
    new instruction at one pc of one program, or retracts the latest edit
    there. After every entry only the certificates whose reads include the
    edited pc are re-derived; the verdicts are compared with a cold
    rederivation of the whole pair."""
    rng = random.Random(seed)
    pairs = [w for w in W if w["sealed"]][:40]
    state = {w["tag"]: {"new": list(w["new"]), "old": list(w["old"]), "v": w["v"],
                        "hist": {}, "cert": certify(w["new"], w["old"], w["v"])[1]} for w in pairs}
    log, inc_pcs, cold_pcs, mism, t_inc, t_cold = 0, 0, 0, 0, 0.0, 0.0
    for _ in range(steps):
        w = rng.choice(pairs)
        S = state[w["tag"]]
        side = rng.choice(["new", "old"])
        p = len(S[side])
        pc = rng.randrange(p)
        key = (side, pc)
        if S["hist"].get(key) and rng.random() < 0.4:
            S[side][pc] = S["hist"][key].pop()   # retract: back to the value before the latest edit
        else:
            S["hist"].setdefault(key, []).append(S[side][pc])
            S[side][pc] = rprog(rng, S["v"], p)[0]
        log += 1
        t0 = time.perf_counter()
        for q in range(p):
            reads = S["cert"][q][2]
            if (side == "new" and q == pc) or (side == "old" and pc in reads):
                S["cert"][q] = certify_pc(S["new"], S["old"], q, S["v"])
                inc_pcs += 1
        t_inc += time.perf_counter() - t0
        t1 = time.perf_counter()
        ok, cold = certify(S["new"], S["old"], S["v"])
        t_cold += time.perf_counter() - t1
        cold_pcs += p
        mism += [c[0] is not None for c in cold] != [c[0] is not None for c in S["cert"]]
    return {"entries": log, "pairs": len(pairs), "pcs_rederived": inc_pcs, "pcs_cold": cold_pcs,
            "verdict_mismatches": mism, "incremental_s": round(t_inc, 4), "cold_s": round(t_cold, 4)}


if __name__ == "__main__":
    main()
