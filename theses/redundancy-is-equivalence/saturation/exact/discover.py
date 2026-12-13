"""Discover rewrite rules that gcc and clang both miss, and prove them.

rules.py and store.py learn rules from what the corpus already contains.
This finds rules nobody wrote, then keeps only the ones the state-of-the-art
compilers do not already apply.

1. Enumerate. Every term over two 64-bit inputs a, b, a few constants and
   the operators + - * neg & | ^ ~ and shifts by a constant, built bottom up
   one level of operators at a time, keeping one representative per
   behaviour on a fixed sample (the cheapest by operator latency). A new
   term whose behaviour matches an existing, cheaper representative is a
   candidate rule: new term -> representative. Its children are
   representatives themselves, so the rule is new only at its root (the
   Ruler discipline: nothing below the root rewrites further, which keeps
   the set small and free of rules that only restate a smaller one inside).
   Candidates equal up to renaming a and b or swapping commutative
   arguments count once.

2. Prove. Every candidate goes to the 64-bit bit-vector decider (bv.py):
   equal for every pair of 64-bit inputs, or dropped. A refuted candidate
   is a sample collision and is counted.

3. Ask the compilers. Each proved rule's two sides become C functions over
   unsigned 64-bit integers (wrapping, as the engine; >> is arithmetic via a
   signed cast). Both are compiled in one file per compiler with -O2, the
   object is disassembled, and each function's instructions are counted
   (ret and padding excluded). A rule is a compiler miss when, under both
   gcc and clang, the left side compiles to strictly more instructions
   than the right side AND llvm-mca (block reciprocal throughput, default
   CPU) scores it strictly slower. Instruction count alone is not enough:
   a register move the calling convention forces can make a left side one
   instruction longer with no real cost, and llvm-mca catches those.
   Rules whose sides hold an operator applied to constants only (which
   any compiler folds) are left out.

4. Reduce. Misses are tested against each other: a miss is dropped when
   rewriting its left side with the other misses (smaller left sides first,
   to a fixpoint, any position) already reaches the right side or a term
   that compiles no worse. What remains is the generating set.

Usage: python3 discover.py OUT.json [K]
"""

import collections
import json
import os
import re
import subprocess
import sys
import tempfile
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from bv import decide  # noqa: E402
from synth import LAT, NS, apply, hrows, i64  # noqa: E402
from units import sexpr  # noqa: E402

VARS = ("a", "b")
CONSTS = (0, 1, 2, 3, -1, 63)
SHIFTS = (1, 2, 63)
UNARY = ("neg", "~")
BIN = ("+", "-", "*", "&", "|", "^")
COMMUT = {"+", "*", "&", "|", "^"}


def lat(op):
    return LAT.get(op, 1)


def sample_inputs():
    rng = np.random.default_rng(7)
    edge = [0, 1, -1, 2, 3, 63, 64, (1 << 63) - 1, -(1 << 63), 255, 256, -2, 1 << 32, (1 << 32) - 1]
    cols = []
    for k in range(2):
        e = edge[k::1] + edge[:k]
        r = rng.integers(-(1 << 63), (1 << 63) - 1, size=NS - len(e), dtype=np.int64)
        cols.append(np.array([i64(x) for x in e] + [int(x) for x in r], dtype=np.int64))
    # small values too, where many identities are decided
    cols[1][-12:] = np.arange(-6, 6)
    cols[0][-12:] = np.arange(5, -7, -1)
    return {"a": cols[0], "b": cols[1]}


def canon(t):
    """Commutative arguments sorted and inputs renamed in order of first
    appearance, so equal-up-to-renaming candidates collapse."""
    def srt(u):
        if isinstance(u, str):
            return u
        k = [srt(x) for x in u[1:]]
        if u[0] in COMMUT:
            k.sort(key=sexpr)
        return (u[0], *k)
    names = {}

    def ren(u):
        if isinstance(u, str):
            if u in VARS:
                if u not in names:
                    names[u] = VARS[len(names)]
                return names[u]
            return u
        return (u[0], *[ren(x) for x in u[1:]])
    return srt(ren(srt(t)))


def constant_node(t):
    """An operator whose arguments are all constants (a compiler folds it)."""
    if isinstance(t, str):
        return False
    if all(isinstance(x, str) and x not in VARS for x in t[1:]):
        return True
    return any(constant_node(x) for x in t[1:])


def tcost(t):
    if isinstance(t, str):
        return 0
    return lat(t[0]) + sum(tcost(x) for x in t[1:])


def enumerate_terms(K):
    """Representatives per level and the candidate rules found on the way."""
    ins = sample_inputs()
    best = {}                      # behaviour key -> (cost, term)
    levels = []                    # per level: (values, costs, terms)
    cands = {}                     # canon(lhs) -> (lhs, rhs)

    def offer(vals, costs, terms, keep):
        kv, kc, kt = [], [], []
        h1, h2 = hrows(vals)
        for n in range(len(terms)):
            key = (int(h1[n]), int(h2[n]))
            c = int(costs[n])
            old = best.get(key)
            if old is None:
                best[key] = (c, terms[n])
                if keep:
                    kv.append(vals[n]); kc.append(c); kt.append(terms[n])
            elif c > old[0]:
                lhs = terms[n]
                ck = canon(lhs)
                if ck not in cands:
                    cands[ck] = (lhs, old[1], key)
            elif c < old[0]:
                # a cheaper term for a known behaviour: the old one becomes a
                # candidate left side (it is built from representatives too)
                lhs = old[1]
                best[key] = (c, terms[n])
                if not isinstance(lhs, str):
                    ck = canon(lhs)
                    if ck not in cands:
                        cands[ck] = (lhs, terms[n], key)
        return np.array(kv, dtype=np.int64).reshape(-1, NS), np.array(kc, dtype=np.int64), kt

    leaves = [(v, ins[v]) for v in VARS] + [(str(c), np.full(NS, c, dtype=np.int64)) for c in CONSTS]
    levels.append(offer(np.array([v for _, v in leaves]), np.zeros(len(leaves)), [n for n, _ in leaves], True))
    cvec = {s: np.full(NS, s, dtype=np.int64) for s in SHIFTS}
    for k in range(1, K + 1):
        keep = k < K
        V, C, T = levels[k - 1]
        outs = []
        for op in UNARY:
            outs.append((apply(op, V), C + lat(op), [(op, t) for t in T]))
        for s in SHIFTS:
            for op in ("<<", ">>"):
                outs.append((apply(op, V, cvec[s][None, :]), C + 1, [(op, t, str(s)) for t in T]))
        for i in range(k):
            j = k - 1 - i
            A, CA, TA = levels[i]
            B, CB, TB = levels[j]
            if len(TA) == 0 or len(TB) == 0:
                continue
            for op in BIN:
                if op in COMMUT and j < i:
                    continue
                vals = apply(op, A[:, None, :], B[None, :, :]).reshape(-1, NS)
                cs = (CA[:, None] + CB[None, :] + lat(op)).reshape(-1)
                terms = [(op, ta, tb) for ta in TA for tb in TB]
                outs.append((vals, cs, terms))
        V2, C2, T2 = [], [], []
        for vals, cs, terms in outs:
            v, c, t = offer(vals, cs, terms, keep)
            V2.append(v); C2.append(c); T2 += t
        levels.append((np.concatenate(V2) if V2 else np.zeros((0, NS), dtype=np.int64),
                       np.concatenate(C2) if C2 else np.zeros(0, dtype=np.int64), T2))
        print(f"level {k}: {len(T2)} new representatives, {len(cands)} candidates so far", flush=True)
    # a candidate's right side is the representative at the end of the run
    out = []
    for ck, (lhs, rhs, key) in cands.items():
        rep = best[key][1]
        if tcost(rep) < tcost(lhs):
            out.append((lhs, rep))
    return out, len(best)


# ------------------------------------------------------------------ C side

def cexpr(t):
    if isinstance(t, str):
        if t in VARS:
            return t
        return f"((u){int(t)}L)"
    op, *k = t
    if op == "neg":
        return f"(-{cexpr(k[0])})"
    if op == "~":
        return f"(~{cexpr(k[0])})"
    if op == ">>":
        return f"((u)((s){cexpr(k[0])} >> {int(k[1])}))"
    if op == "<<":
        return f"({cexpr(k[0])} << {int(k[1])})"
    return f"({cexpr(k[0])} {op} {cexpr(k[1])})"


SKIP = re.compile(r"^\s*(ret|endbr64|nop|xchg\s+%ax,%ax|data16|cs nopw|int3)")


def compile_count(funcs, cc, workdir, mca_for=None, chunk=20000):
    """{name: (instructions, mca_throughput)} for each C function body,
    compiled in files of at most CHUNK functions."""
    if len(funcs) > chunk:
        out = {}
        for i in range(0, len(funcs), chunk):
            out.update(compile_count(funcs[i:i + chunk], cc, workdir, mca_for, chunk))
        return out
    src = os.path.join(workdir, f"d_{cc}.c")
    obj = os.path.join(workdir, f"d_{cc}.o")
    asm = os.path.join(workdir, f"d_{cc}.s")
    with open(src, "w") as f:
        f.write("typedef unsigned long u; typedef long s;\n")
        for name, body in funcs:
            f.write(f"u {name}(u a, u b) {{ return {body}; }}\n")
    subprocess.run([cc, "-O2", "-w", "-c", src, "-o", obj], check=True)
    subprocess.run([cc, "-O2", "-w", "-S", src, "-o", asm], check=True)
    dis = subprocess.run(["objdump", "-d", "--no-show-raw-insn", obj], capture_output=True, text=True, check=True).stdout
    counts, cur = {}, None
    for line in dis.splitlines():
        m = re.match(r"^[0-9a-f]+ <(\w+)>:", line)
        if m:
            cur = m.group(1)
            counts[cur] = 0
            continue
        if cur and re.match(r"^\s+[0-9a-f]+:\s", line):
            ins = line.split(":", 1)[1].strip()
            if ins and not SKIP.match(ins):
                counts[cur] += 1
    # llvm-mca per function from the assembly
    mca = {}
    body, cur = [], None
    for line in open(asm):
        m = re.match(r"^(\w+):", line)
        if m and not line.startswith(".L"):
            cur, body = m.group(1), []
            continue
        if cur is None:
            continue
        st = line.strip()
        if st.startswith("ret"):
            mca[cur] = "\n".join(body)
            cur = None
        elif st and not st.startswith(".") and not st.endswith(":"):
            body.append(st)
    thr = {}
    for name, b in mca.items():
        if mca_for is not None and name not in mca_for:
            continue
        if not b:
            thr[name] = 0.0
            continue
        r = subprocess.run(["llvm-mca", "-iterations=100"], input=b, capture_output=True, text=True)
        m = re.search(r"Block RThroughput:\s*([0-9.]+)", r.stdout)
        thr[name] = float(m.group(1)) if m else None
    return {n: (counts.get(n), thr.get(n)) for n, _ in funcs}


# ------------------------------------------------------------------ reduce

def match(p, t, b):
    if isinstance(p, str) and p in VARS:
        if p in b:
            return b[p] == t
        b[p] = t
        return True
    if isinstance(p, str) or isinstance(t, str):
        return p == t
    if p[0] != t[0] or len(p) != len(t):
        return False
    if p[0] in COMMUT and len(p) == 3:
        for order in ((t[1], t[2]), (t[2], t[1])):
            bb = dict(b)
            if match(p[1], order[0], bb) and match(p[2], order[1], bb):
                b.clear(); b.update(bb)
                return True
        return False
    return all(match(x, y, b) for x, y in zip(p[1:], t[1:]))


def subst(t, b):
    if isinstance(t, str):
        return b.get(t, t) if t in VARS else t
    return (t[0], *[subst(x, b) for x in t[1:]])


def rewrite_once(t, rules):
    for lhs, rhs in rules:
        b = {}
        if match(lhs, t, b):
            return subst(rhs, b)
    if isinstance(t, str):
        return None
    for i, x in enumerate(t[1:], 1):
        r = rewrite_once(x, rules)
        if r is not None:
            return (*t[:i], r, *t[i + 1:])
    return None


def normalize(t, rules, cap=50):
    for _ in range(cap):
        r = rewrite_once(t, rules)
        if r is None or tcost(r) >= tcost(t):
            return t
        t = r
    return t


def main():
    out = sys.argv[1]
    K = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    t0 = time.time()
    cands, nrep = enumerate_terms(K)
    t_enum = time.time() - t0
    print(f"{len(cands)} candidates over {nrep} behaviours in {t_enum:.0f} s", flush=True)

    proved, refuted, unknown = [], 0, 0
    t1 = time.time()
    for n, (lhs, rhs) in enumerate(cands):
        try:
            v = decide(sexpr(lhs), sexpr(rhs), 4000)[0]
        except Exception:
            v = "unknown"
        if v == "equal":
            proved.append((lhs, rhs))
        elif v == "differ":
            refuted += 1
        else:
            unknown += 1
        if n % 2000 == 0:
            print(f"  proved {len(proved)} refuted {refuted} unknown {unknown} of {n}", flush=True)
    t_prove = time.time() - t1

    work = tempfile.mkdtemp(prefix="discover_")
    funcs = []
    for n, (lhs, rhs) in enumerate(proved):
        funcs.append((f"L{n}", cexpr(lhs)))
        funcs.append((f"R{n}", cexpr(rhs)))
    res = {cc: compile_count(funcs, cc, work, mca_for=set()) for cc in ("gcc", "clang")}
    # llvm-mca only for the pairs both compilers miss by instruction count
    hot = set()
    for n in range(len(proved)):
        if all(res[cc][f"L{n}"][0] > res[cc][f"R{n}"][0] for cc in res):
            hot |= {f"L{n}", f"R{n}"}
    mfuncs = [f for f in funcs if f[0] in hot]
    if mfuncs:
        for cc in res:
            m = compile_count(mfuncs, cc, work, mca_for=hot)
            for k, v in m.items():
                res[cc][k] = (res[cc][k][0], v[1])
    import shutil
    shutil.rmtree(work, ignore_errors=True)
    vers = {cc: subprocess.run([cc, "--version"], capture_output=True, text=True).stdout.splitlines()[0] for cc in ("gcc", "clang")}

    rows = []
    for n, (lhs, rhs) in enumerate(proved):
        g = (res["gcc"][f"L{n}"], res["gcc"][f"R{n}"])
        c = (res["clang"][f"L{n}"], res["clang"][f"R{n}"])
        rows.append({"lhs": sexpr(lhs), "rhs": sexpr(rhs), "cost": [tcost(lhs), tcost(rhs)],
                     "gcc_ins": [g[0][0], g[1][0]], "clang_ins": [c[0][0], c[1][0]],
                     "gcc_mca": [g[0][1], g[1][1]], "clang_mca": [c[0][1], c[1][1]],
                     "_t": (lhs, rhs)})
    def loses(r, cc):
        i, m = r[cc + "_ins"], r[cc + "_mca"]
        return i[0] > i[1] and None not in m and m[0] > m[1]

    by_count = [r for r in rows if r["gcc_ins"][0] > r["gcc_ins"][1] and r["clang_ins"][0] > r["clang_ins"][1]]
    miss = [r for r in by_count if loses(r, "gcc") and loses(r, "clang")
            and not constant_node(r["_t"][0]) and not constant_node(r["_t"][1])]
    one = [r for r in rows if (r["gcc_ins"][0] > r["gcc_ins"][1]) != (r["clang_ins"][0] > r["clang_ins"][1])]

    # reduce: drop a miss the others already derive
    miss.sort(key=lambda r: (tcost(r["_t"][0]), r["lhs"]))
    gen = []
    for r in miss:
        lhs, rhs = r["_t"]
        others = [m["_t"] for m in miss if m is not r]
        nf = normalize(lhs, others)
        r["derived_by_others"] = nf != lhs and tcost(nf) <= tcost(rhs)
        if not r["derived_by_others"]:
            gen.append(r)
    for r in rows:
        r.pop("_t")
    stats = {"K": K, "vars": VARS, "constants": CONSTS, "shift_amounts": SHIFTS,
             "behaviours": nrep, "candidates": len(cands), "proved": len(proved), "refuted": refuted,
             "unknown": unknown, "fewer_instructions_both": len(by_count), "compiler_misses_both": len(miss), "missed_by_one_compiler": len(one),
             "generating_set": len(gen), "seconds": {"enumerate": round(t_enum, 1), "prove": round(t_prove, 1),
                                                    "total": round(time.time() - t0, 1)},
             "compilers": vers, "flags": "-O2, default target (x86-64 baseline)"}
    json.dump({"stats": stats, "generating_set": gen, "misses": miss, "proved": rows}, open(out, "w"), indent=1)
    print(json.dumps(stats, indent=1))


if __name__ == "__main__":
    main()
