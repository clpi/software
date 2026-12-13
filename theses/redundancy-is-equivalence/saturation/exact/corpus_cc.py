"""Proved rewrites of real code that gcc and clang both miss, timed.

discover.py finds rules nobody wrote over two abstract inputs; few of them
ever meet code (4 fire on the sealed half). This starts from the code that
exists instead. Every operator subterm of every Idol and C component the
front ends read (at most three inputs, at most six constants) is a target.

1. Enumerate. For the subterm's own inputs (each with its C type, or int64
   for Idol) and constants, every term of at most K operators is built
   bottom up, as in synth.py, but where synth keeps one term per behaviour
   this keeps, for each behaviour a real subterm has, up to ALTS distinct
   terms (cheapest by operator latency first). They are the candidates:
   they agree with the subterm on every sample.

2. Ask the compilers first. The subterm and each candidate become C
   functions with the term language's exact 64-bit semantics (cmp_cc.to_c,
   both of its division spellings, the smaller count kept, so the
   compilers get their best case) and each input's C type. Both are
   compiled by gcc and clang at -O2 and their instructions counted; a
   candidate survives only if it is strictly smaller under BOTH compilers,
   and then only if llvm-mca scores it strictly faster under both too.

3. Prove. A survivor counts only once the normal form or the 64-bit
   solver proves it equal to the subterm for every input of its domain.
   The cheapest proved survivor (by the slower compiler's llvm-mca score)
   is the subterm's rewrite: a compiler miss on real code.

4. Time. Each miss and its subterm are compiled into one benchmark per
   compiler, each over the same arrays of inputs drawn from the domain,
   the function inlined into its loop as real code would have it; the sum
   of results must agree (a check independent of the proof), and ns per
   element is the best of five runs. A compiler barrier between passes
   keeps the compiler from computing a pass once and reusing it (the loop
   functions read only static memory, so either compiler may infer them
   pure).

Usage: python3 corpus_cc.py OUT.json IDOL_LIB C_ROOT ...
"""

import json
import os
import random
import re
import subprocess
import sys
import tempfile
import time

import numpy as np

EXACT = os.environ.get("EXACT_DIR") or os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, EXACT)
from cmp_cc import CT, SPELLINGS, Skip, cname, count, to_c  # noqa: E402
from loops import exact  # noqa: E402
from synth import (COMM, DIV, K, LAT, NONC, NS, SHIFT, UN, Library, Synth, apply, cost, evaluate,  # noqa: E402
                   hkey, hrows, masked_inputs, replace, samples, subterms)
from units import collect_cached, sexpr  # noqa: E402

ALTS = 8          # candidates kept per behaviour


class Alts(Library):
    """synth's Library, also keeping up to ALTS distinct terms for each of
    the target behaviours (those the real subterms have)."""

    def __init__(self, inputs, consts, targets):
        self.targets = set(targets)
        self.t1 = np.array(sorted({k[0] for k in self.targets}), dtype=np.int64)
        self.alts = {k: [] for k in self.targets}
        super().__init__(inputs, consts)

    def _note(self, h1, h2, cc, refs):
        hit = np.nonzero(np.isin(h1, self.t1))[0]
        for n in hit:
            key = (int(h1[n]), int(h2[n]))
            lst = self.alts.get(key)
            if lst is None:
                continue
            c = int(cc[n])
            if len(lst) >= ALTS and c >= lst[-1][0]:
                continue
            if isinstance(refs, tuple):
                op, RA, RB = refs
                r = (op, RA[n // len(RB)], RB[n % len(RB)])
            else:
                r = refs[n]
            if any(r == x[1] for x in lst):
                continue
            lst.append((c, r))
            lst.sort(key=lambda x: x[0])
            del lst[ALTS:]

    def level(self, V, C, refs):
        h1, h2 = hrows(V)
        self._note(h1, h2, C, refs)
        super().level(V, C, refs)

    def level_blocks(self, blocks, keep=True):
        # each block is still evaluated only when the parent reaches it,
        # which bounds memory; it is noted on the way
        def lazy(m, cc, refs):
            def go():
                mm = m() if callable(m) else m
                if len(mm):
                    h1, h2 = hrows(mm)
                    self._note(h1, h2, cc, refs)
                return mm
            return go
        super().level_blocks([(lazy(m, cc, refs), cc, refs) for m, cc, refs in blocks], keep)


def components(idol, roots):
    units, _ = collect_cached(idol, roots, [])
    out = []
    for u in units:
        if u.lang == "py":
            continue
        doms = dict(u.types) if u.lang == "c" else {}
        for name, t in u.comps.items():
            if not isinstance(t, str):
                out.append((f"{u.lang} {u.site}:{name}", t, doms))
    return out


def asm_bodies(asm):
    """{function: [instruction lines]} from a gcc or clang .s file."""
    out, cur, body = {}, None, []
    for line in open(asm):
        m = re.match(r"^([A-Za-z_]\w*):", line)
        if m:
            # A function ends at the next function label, not its first
            # ret: early returns have later basic blocks that must score.
            if cur is not None:
                out[cur] = body
            cur, body = m.group(1), []
            continue
        if cur is None:
            continue
        st = line.strip()
        if st.startswith("ret"):
            continue
        if st and not st.startswith((".", "#")) and not st.endswith(":"):
            body.append(st)
    if cur is not None:
        out[cur] = body
    return out


def mca(lines):
    if not lines:
        return None  # no body is no measurement, never zero throughput
    r = subprocess.run(["llvm-mca", "-iterations=100"], input="\n".join(lines), capture_output=True, text=True)
    m = re.search(r"Block RThroughput:\s*([0-9.]+)", r.stdout)
    return float(m.group(1)) if m else None


def compile_all(funcs, d, cc):
    """{name: (instructions, {spelling: asm lines})}, instructions the min
    over the division spellings."""
    cnt, bodies = {}, {}
    for k, pre in enumerate(SPELLINGS):
        src, obj, asm = (os.path.join(d, f"f{k}_{cc}.{e}") for e in ("c", "o", "s"))
        with open(src, "w") as f:
            f.write(pre + "\n".join(funcs) + "\n")
        subprocess.run([cc, "-O2", "-w", "-c", src, "-o", obj], check=True)
        subprocess.run([cc, "-O2", "-w", "-S", src, "-o", asm], check=True)
        b = asm_bodies(asm)
        for f, c in count(obj, cc).items():
            if f not in cnt or c < cnt[f]:
                cnt[f], bodies[f] = c, b.get(f, [])
    return cnt, bodies


def enum_group(arg):
    """Candidates for every subterm that needs library lk."""
    lk, items = arg
    rng = random.Random(0x5EED)
    vals = {n: samples(dm, rng) for n, dm in lk[0]}
    tk = {}
    for key, s, (lk_, ins, names, c0) in items:
        tk[key] = hkey(evaluate(s, {x: vals[names[x]] for x in ins}, {}))
    try:
        lib = Alts(vals, list(lk[1]), tk.values())
    except MemoryError:     # counted, never silently dropped
        return {("__skipped__", repr(lk)): len(items)}
    out = {}
    for key, s, (lk_, ins, names, c0) in items:
        back = {n: x for x, n in names.items()}
        cs = [c for c in (replace(lib.term(r), back) for _, r in lib.alts.get(tk[key], [])) if c != s]
        if cs:
            out[key] = cs
    return out


def main():
    out_p, idol = sys.argv[1:3]
    roots = sys.argv[3:]
    t0 = time.time()
    comps = components(idol, roots)
    if os.environ.get("CORPUS_LIMIT"):        # for a quick trial only
        comps = comps[:int(os.environ["CORPUS_LIMIT"])]
    sy = Synth()
    jobs = {}
    for site, t, doms in comps:
        for s in subterms(t, set()):
            d = {v: doms.get(v, "i64") for v in doms}
            key = (s, tuple(sorted(d.items())))
            if key in jobs:
                jobs[key][2].append(site)
                continue
            pl = sy.plan(s, d)
            if pl is not None:
                jobs[key] = (s, d, [site], pl)
    groups = {}
    for key, (s, d, sites, pl) in jobs.items():
        groups.setdefault(pl[0], []).append(key)
    stats = {"components": len(comps), "subterms": len(jobs), "libraries": len(groups)}

    # 1. enumerate: candidates per subterm, one library per worker task
    cands = {}
    work = [(lk, [(key, jobs[key][0], jobs[key][3]) for key in groups[lk]]) for lk in sorted(groups, key=repr)]
    nproc = int(os.environ.get("CORPUS_PROCS", "3"))
    if nproc > 1:
        import multiprocessing as mp
        with mp.get_context("fork").Pool(nproc, maxtasksperchild=50) as pool:
            for part in pool.imap_unordered(enum_group, work, chunksize=1):
                cands.update(part)
    else:
        for w in work:
            cands.update(enum_group(w))
    skipped = {k: v for k, v in cands.items() if k[0] == "__skipped__"}
    for k in skipped:
        del cands[k]
    stats["libraries_out_of_memory"] = len(skipped)
    stats["subterms_in_those"] = sum(skipped.values())
    stats["subterms_with_candidates"] = len(cands)
    stats["candidates"] = sum(len(v) for v in cands.values())
    stats["enumerate_s"] = round(time.time() - t0, 1)

    # 2. compile every subterm and candidate, both compilers
    t1 = time.time()
    funcs, fmeta = [], {}
    for i, (key, cs) in enumerate(sorted(cands.items(), key=lambda kv: repr(kv[0]))):
        s, d, sites, (lk_, ins, names, c0) = jobs[key]
        idoms = dict(lk_[0])
        params = ", ".join(f"{CT.get(idoms[names[x]], 'int64_t')} {cname(names[x])}" for x in sorted(ins, key=repr)) or "void"
        try:
            body = [to_c(replace(t, names)) for t in [s] + cs]
        except Skip:
            continue
        for j, b in enumerate(body):
            fn = f"t{i}_{j}"
            funcs.append(f"__attribute__((noinline)) int64_t {fn}({params}) {{ return {b}; }}")
        fmeta[i] = (key, params, body)
    with tempfile.TemporaryDirectory() as d:
        res = {cc: compile_all(funcs, d, cc) for cc in ("gcc", "clang")}
    stats["compiled_subterms"] = len(fmeta)
    stats["compile_s"] = round(time.time() - t1, 1)

    # survivors: strictly fewer instructions under both, then strictly
    # faster under llvm-mca under both
    t2 = time.time()
    surv = {}
    n_ins = 0
    for i, (key, params, body) in fmeta.items():
        base = {cc: res[cc][0].get(f"t{i}_0") for cc in res}
        if None in base.values():
            continue
        ok = []
        for j in range(1, len(body)):
            c = {cc: res[cc][0].get(f"t{i}_{j}") for cc in res}
            if None not in c.values() and all(c[cc] < base[cc] for cc in res):
                ok.append(j)
        if not ok:
            continue
        n_ins += 1
        m0 = {cc: mca(res[cc][1][f"t{i}_0"]) for cc in res}
        good = []
        for j in ok:
            mj = {cc: mca(res[cc][1][f"t{i}_{j}"]) for cc in res}
            if all(m0[cc] is not None and mj[cc] is not None and mj[cc] < m0[cc] for cc in res):
                good.append((max(mj.values()), sum(res[cc][0][f"t{i}_{j}"] for cc in res), j, mj))
        if good:
            surv[i] = (sorted(good), m0)
    stats["fewer_instructions_both"] = n_ins
    stats["faster_mca_both"] = len(surv)

    # 3. prove the best survivor of each subterm (next one if it fails)
    misses = []
    pst = {"nf": 0, "solver": 0, "differ": 0, "unknown": 0}
    for i, (good, m0) in surv.items():
        key, params, body = fmeta[i]
        s, d, sites, (lk_, ins, names, c0) = jobs[key]
        dd = {x: d.get(x, "i64") for x in ins if isinstance(x, str)}
        cs = cands[key]
        for _, _, j, mj in good:
            how = exact(masked_inputs(s, dd), masked_inputs(cs[j - 1], dd), 60000)
            pst[how if how in pst else "unknown"] += 1
            if how in ("nf", "solver"):
                misses.append({"i": i, "before": sexpr(s), "after": sexpr(cs[j - 1]), "domains": dd,
                               "sites": sorted(set(sites)), "proof": how, "params": params,
                               "c_before": body[0], "c_after": body[j],
                               "gcc_ins": [res["gcc"][0][f"t{i}_0"], res["gcc"][0][f"t{i}_{j}"]],
                               "clang_ins": [res["clang"][0][f"t{i}_0"], res["clang"][0][f"t{i}_{j}"]],
                               "gcc_mca": [m0["gcc"], mj["gcc"]], "clang_mca": [m0["clang"], mj["clang"]]})
                break
    stats["proofs"] = pst
    stats["misses"] = len(misses)
    stats["miss_sites"] = len({x for m in misses for x in m["sites"]})
    stats["misses_by_language"] = {lang: sum(1 for m in misses if any(x.startswith(lang + " ") for x in m["sites"]))
                                   for lang in ("idol", "c")}
    stats["select_prove_s"] = round(time.time() - t2, 1)

    # 4. time: each miss inlined into a loop over the same inputs
    t3 = time.time()
    timing = bench(misses)
    stats["timing"] = timing
    stats["bench_s"] = round(time.time() - t3, 1)
    stats["wall_s"] = round(time.time() - t0, 1)
    stats["compilers"] = {cc: subprocess.run([cc, "--version"], capture_output=True, text=True).stdout.splitlines()[0]
                          for cc in ("gcc", "clang")}
    json.dump({"stats": stats, "misses": misses}, open(out_p, "w"), indent=1)
    print(json.dumps(stats, indent=1))


N_IN = 1 << 14     # inputs per benchmark array
REPS = 64          # passes over the array per timed run


def bench(misses):
    """ns per element for each miss's before and after, per compiler, each
    inlined into a loop that sums its results over the same inputs."""
    if not misses:
        return {}
    rng = random.Random(0xBE7C)
    src = ["#include <stdint.h>", "#include <stdio.h>", "#include <time.h>", "#include <stdlib.h>"]
    src += [SPELLINGS[0]]
    src.append(f"static uint64_t A[3][{N_IN}];")
    src.append("static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }")
    drv = ["int main(int argc, char **argv) {", "  uint64_t sb, sa; double tb, ta, t;"]
    for n, m in enumerate(misses):
        ps = [p.rsplit(" ", 1) for p in m["params"].split(", ")] if m["params"] != "void" else []
        types = [p[0] for p in ps]
        for tag in ("before", "after"):
            src.append(f"static inline int64_t {tag}_{n}({m['params']}) {{ return {m['c_' + tag]}; }}")
            args = ", ".join(f"({ty})A[{k}][i]" for k, ty in enumerate(types))
            src.append(f"__attribute__((noinline)) uint64_t loop_{tag}_{n}(void) {{ uint64_t s = 0; "
                       f"for (int i = 0; i < {N_IN}; i++) s += (uint64_t){tag}_{n}({args}); return s; }}")
        for tag, v in (("before", "b"), ("after", "a")):
            drv.append(f"  s{v} = 0; t{v} = 1e30; for (int r = 0; r < 5; r++) {{ t = now(); uint64_t s = 0;"
                       f" for (int k = 0; k < {REPS}; k++) {{ __asm__ volatile(\"\" ::: \"memory\"); s += loop_{tag}_{n}(); }} t = now() - t; if (t < t{v}) t{v} = t; s{v} = s; }}")
        drv.append(f'  printf("{n} %d %.4f %.4f\\n", sb == sa, tb / {N_IN * REPS}.0, ta / {N_IN * REPS}.0);')
    # inputs: each column drawn from the widest domain any miss gives it;
    # every function casts to its own parameter type, as a store to a
    # variable of that type would
    drv.insert(2, "  srand(12345); for (int k = 0; k < 3; k++) for (int i = 0; i < "
               f"{N_IN}; i++) A[k][i] = ((uint64_t)rand() << 42) ^ ((uint64_t)rand() << 21) ^ (uint64_t)rand() ^ (i % 7 == 0 ? 0 : (uint64_t)(i & 255));")
    drv.append("  return 0; }")
    out = {}
    with tempfile.TemporaryDirectory() as d:
        c = os.path.join(d, "bench.c")
        open(c, "w").write("\n".join(src + drv) + "\n")
        for cc in ("gcc", "clang"):
            exe = os.path.join(d, f"b_{cc}")
            subprocess.run([cc, "-O2", "-w", c, "-o", exe], check=True)
            lines = subprocess.run([exe], capture_output=True, text=True, check=True).stdout.split("\n")
            agree = faster = slower = 0
            tb = ta = 0.0
            for line in lines:
                if not line.strip():
                    continue
                n, same, b, a = line.split()
                n, b, a = int(n), float(b), float(a)
                misses[n][cc + "_ns"] = [b, a]
                misses[n][cc + "_same_sum"] = same == "1"
                agree += same == "1"
                faster += a < b * 0.97
                slower += a > b * 1.03
                tb += b
                ta += a
            out[cc] = {"sums_agree": agree, "of": len(misses), "faster_3pct": faster, "slower_3pct": slower,
                       "ns_per_element_before": round(tb, 3), "ns_per_element_after": round(ta, 3)}
    return out


if __name__ == "__main__":
    main()
