"""Learn simulation rules from certificates found without rules, prove each
once in Lean, and use them as forcing-rule schemas on sealed programs.

Starting from no rules at all: on the learning half of the workload, every
pc is certified by running the old program from every memory
(`discover.certify(..., use_rules=False)`). For each pc, the run taken
from each memory is recorded with the case the new instruction took
(guard true or false). When every memory in one case takes the same path
(the same old pcs, instruction kinds and branch outcomes), the pc has a
path shape. Shapes are grouped and anti-unified: positions holding equal
values in every instance share one hole, and positions constant in every
instance may stay literal. Each candidate becomes a Lean lemma

    new pc = N(holes) -> old pc = O1(holes) -> old q1 = O2(holes) -> ...
      -> PcSim new old pc

stated for every memory width and program size, with a proof built from
the path's own constructors. Lean decides: a candidate whose proof does
not check is dropped, never used. Only lemmas Lean accepts become rules.

On the sealed half, a learned rule is a forcing schema (idol-lib
metamath/contract.md): the site pattern pins every hole, each further
premise is read off the old program at a pinned pc, and equality is
checked in that instance's own context.
"""

import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import discover as D  # noqa: E402


def case_of(ins, mem):
    k = ins[0]
    if k in ("branch", "atw"):
        return bool(D.ev(ins[1], mem))
    return None


def run_hits(old, pc, mem, goal, fuel):
    """Every prefix of old's run from (pc, mem) that ends at goal, as
    {length: [(pc, case)]}. A run can meet its goal more than once (a write
    that leaves memory as it was), so the shortest is not always the one
    every memory shares."""
    s, out, hits = (pc, mem), [], {}
    for _ in range(fuel + 1):
        if s == goal:
            hits[len(out)] = list(out)
        ins = old[s[0]]
        r = D.execute(ins, s[1])
        if r is None:
            break
        out.append((s[0], case_of(ins, s[1])))
        s = r
    return hits


def shape_of(new, old, pc, v):
    """{new case: [(old pc, case)]}: for each case of the new instruction,
    the shortest path every memory in that case takes alike; None if there
    is none."""
    fuel = len(old) * (1 << v)
    common = {}
    for mem in range(1 << v):
        r = D.execute(new[pc], mem)
        if r is None:
            continue
        c = case_of(new[pc], mem)
        hits = run_hits(old, pc, mem, r, fuel)
        if not hits:
            return None
        if c not in common:
            common[c] = hits
        else:
            common[c] = {n: pth for n, pth in common[c].items() if hits.get(n) == pth}
            if not common[c]:
                return None
    return {c: h[min(h)] for c, h in common.items()}


# ---------------------------------------------------------------- abstraction

def slots(ins):
    """An instruction's fields: kind, then each field as (role, value)."""
    k = ins[0]
    if k == "halt":
        return []
    if k == "jump":
        return [("pc", ins[1])]
    if k == "branch":
        return [("guard", ins[1]), ("pc", ins[2]), ("pc", ins[3])]
    if k == "write":
        return [("addr", ins[1]), ("guard", ins[2]), ("pc", ins[3])]
    return [("guard", ins[1]), ("addr", ins[2]), ("guard", ins[3]), ("pc", ins[4]), ("pc", ins[5])]


def instance(new, old, pc, paths):
    """The fields of the instance in a fixed order: the site pc, the new
    instruction, then each distinct old pc of the path, in order of first
    visit, with its instruction."""
    order = []   # only the old pcs a path reads: a halted pc reads none
    for c in sorted(paths, key=repr):
        for q, _ in paths[c]:
            if q not in order:
                order.append(q)
    key = (new[pc][0], tuple(old[q][0] for q in order),
           tuple((repr(c), tuple((order.index(q), cc) for q, cc in paths[c])) for c in sorted(paths, key=repr)))
    vals = [("pc", pc)] + slots(new[pc])
    for q in order:
        vals += [("pc", q)] + slots(old[q])
    return key, vals, order


def anti_unify(insts):
    """Hole names for positions: equal values in every instance share one;
    lit marks positions constant in every instance."""
    n = len(insts[0])
    holes, lit = [None] * n, [False] * n
    k = 0
    for i in range(n):
        if holes[i] is not None:
            continue
        holes[i] = f"x{k}"
        k += 1
        for j in range(i + 1, n):
            if holes[j] is None and insts[0][j][0] == insts[0][i][0] and \
                    all(x[j][1] == x[i][1] for x in insts):
                holes[j] = holes[i]
    for i in range(n):
        lit[i] = all(x[i][1] == insts[0][i][1] for x in insts)
    return holes, lit


# ---------------------------------------------------------------- Lean


def lval(role, val):
    if role == "guard":
        return D.lguard(val)
    return str(val)


lemma_binders = []   # the hole order of the last lemma written


def lean_lemma(name, key, holes, lit, sample, literal_roles):
    """A generic lemma for one shape; positions in literal_roles that are
    constant in every instance are written as that constant."""
    n_kind, old_kinds, cases = key
    types = {"pc": "Fin p", "guard": "Guard v", "addr": "Fin v"}
    binders, seen = [], set()
    order_out = []
    term = []
    for i, (role, val) in enumerate(sample):
        if lit[i] and role in literal_roles:
            term.append(lval(role, val))
        else:
            term.append(holes[i])
            if holes[i] not in seen:
                seen.add(holes[i])
                binders.append(f"({holes[i]} : {types[role]})")
                order_out.append(holes[i])
    # walk the fields in the order instance() wrote them
    pos = 0
    site = term[pos]
    pos += 1

    fields = []

    def instr(kind):
        nonlocal pos
        k = len(slots_template(kind))
        f = term[pos:pos + k]
        fields.append(f)
        pos += k
        if kind == "halt":
            return ".halt"
        if kind == "jump":
            return f"(.jump {f[0]})"
        if kind == "branch":
            return f"(.branch {f[0]} {f[1]} {f[2]})"
        if kind == "write":
            return f"(.write {f[0]} {f[1]} {f[2]})"
        return f"(.atomicTestWrite {f[0]} {f[1]} {f[2]} {f[3]} {f[4]})"

    new_i = instr(n_kind)
    hyps = [f"(hn : new {site} = {new_i})"]
    olds = []
    for j, kind in enumerate(old_kinds):
        q = term[pos]
        pos += 1
        olds.append(q)
        hyps.append(f"(h{j} : old {q} = {instr(kind)})")
    # proof: one arm per case of the new step
    arms = []
    ctor = {"halt": [], "jump": [("jump", None)], "write": [("write", None)],
            "branch": [("branchTrue", True), ("branchFalse", False)],
            "atw": [("atomicTrue", True), ("atomicFalse", False)]}[n_kind]
    paths = {c: p for c, p in cases}
    for cname, c in ctor:
        pth = paths.get(repr(c))
        if pth is None:
            return None
        steps, states, mem = [], [], "memory"
        for (j, cc) in pth:
            kind = old_kinds[j]
            f = fields[j + 1]
            if kind == "jump":
                steps.append(f"(by rw [h{j}]; exact .jump _ _)")
                states.append(f"({f[0]}, {mem})")
            elif kind == "write":
                steps.append(f"(by rw [h{j}]; exact .write _ _ _ _)")
                mem = f"(writeBit {mem} {f[0]} (evalGuard {f[1]} {mem}))"
                states.append(f"({f[2]}, {mem})")
            elif kind == "branch":
                steps.append(f"(by rw [h{j}]; exact .branch{'True' if cc else 'False'} _ _ _ _ "
                             f"(by first | assumption | rfl | simp_all [evalGuard]))")
                states.append(f"({f[1] if cc else f[2]}, {mem})")
            else:
                return None
        path = "(.nil _)"
        for st in reversed(steps):
            path = f"(.cons {st} {path})"
        args = {"jump": "_ _", "write": "_ _ _ _", "branchTrue": "_ _ _ _ he", "branchFalse": "_ _ _ _ he",
                "atomicTrue": "_ _ _ _ _ _ he", "atomicFalse": "_ _ _ _ _ _ he"}[cname]
        arms.append(f"  | {cname} {args} => exact ⟨[{', '.join(states)}], {path}⟩")
    body = "  intro memory target after step\n  rw [hn] at step\n"
    body += ("  cases step\n" if not arms else "  cases step with\n" + "\n".join(arms) + "\n")
    lemma_binders.clear()
    lemma_binders.extend(order_out)
    return (f"theorem {name} {{v p : Nat}} (new old : Program v p) {' '.join(binders)}\n    "
            + " ".join(hyps) + f" :\n    PcSim new old {site} := by\n" + body)


def slots_template(kind):
    return {"halt": [], "jump": ["pc"], "branch": ["guard", "pc", "pc"], "write": ["addr", "guard", "pc"],
            "atw": ["guard", "addr", "guard", "pc", "pc"]}[kind]


def check_lemma(text, workdir):
    f = os.path.join(workdir, "LearnedCheck.lean")
    with open(f, "w") as fh:
        fh.write("import Composition.Rules\n\nnamespace Composition.Learned\n\n"
                 "open SoftwareIsComposable SharedStatePrograms OperationalSimulation Composition.Rules\n\n"
                 + text + "\nend Composition.Learned\n")
    r = subprocess.run(["lake", "env", "lean", f], cwd=HERE, capture_output=True, text=True, timeout=600)
    return r.returncode == 0 and "sorry" not in r.stdout, (r.stdout + r.stderr)[-400:]


def learn(pairs, workdir):
    groups = {}
    for w in pairs:
        for pc in range(len(w["new"])):
            sh = shape_of(w["new"], w["old"], pc, w["v"])
            if sh is None:
                continue
            key, vals, order = instance(w["new"], w["old"], pc, sh)
            groups.setdefault(key, []).append(vals)
    rules, tried = [], 0
    for gi, (key, insts) in enumerate(sorted(groups.items(), key=lambda kv: -len(kv[1]))):
        holes, lit = anti_unify(insts)
        for variant, roles in (("general", set()), ("guards", {"guard"}), ("all", {"guard", "addr", "pc"})):
            name = f"learned_{gi}_{variant}"
            text = lean_lemma(name, key, holes, lit, insts[0], roles)
            if text is None:
                break
            tried += 1
            ok, why = check_lemma(text, workdir)
            if ok:
                rules.append({"name": name, "key": key, "holes": holes, "lit": lit, "roles": sorted(roles),
                              "sample": insts[0], "instances": len(insts), "lean": text,
                              "binders": list(lemma_binders), "nhyps": 1 + len(key[1])})
                break
    return rules, len(groups), tried


# ---------------------------------------------------------------- applying


def apply_rule(rule, new, old, pc):
    """Forcing use of one learned rule at pc: read every hole off the
    instance in order, checking each repeated hole and each literal
    against this instance only. Returns the binding or None."""
    n_kind, old_kinds, _ = rule["key"]
    if new[pc][0] != n_kind:
        return None
    b = {}
    vals = [("pc", pc)] + slots(new[pc])
    pos = len(vals)
    # old pcs are read off pinned positions as the walk reaches them
    want = rule["sample"]

    def bind(i, val):
        h = rule["holes"][i]
        if rule["lit"][i] and want[i][0] in rule["roles"]:
            return val == want[i][1]
        if h in b:
            return b[h] == val
        b[h] = val
        return True

    for i, (role, val) in enumerate(vals):
        if not bind(i, val):
            return None
    for kind in old_kinds:
        h = rule["holes"][pos]
        q = b.get(h) if not (rule["lit"][pos] and "pc" in rule["roles"]) else want[pos][1]
        if q is None or not isinstance(q, int) or q >= len(old):
            return None   # this pc is not pinned by an earlier position: no certificate
        if old[q][0] != kind:
            return None
        fields = [("pc", q)] + slots(old[q])
        for k, (role, val) in enumerate(fields):
            if not bind(pos + k, val):
                return None
        pos += len(fields)
    return b


def lean_use(rule, b):
    """The proof term for one use: the lemma with every hole given its
    value from this instance and each premise closed by rfl."""
    role = {}
    for i, h in enumerate(rule["holes"]):
        role.setdefault(h, rule["sample"][i][0])
    args = []
    for h in rule["binders"]:
        v = b[h]
        args.append(D.lguard(v) if role[h] == "guard" else str(v))
    return f"{rule['name']} _ _ " + " ".join(args) + " rfl" * rule["nhyps"]
