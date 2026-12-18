#!/usr/bin/env python3
"""closure-engine: shrink the dependency closure of chosen theorems in any Lean 4 project.

The engine works on the one dependency graph of the elaborated environment: every constant
reachable from the roots, its module, its tags (instance, simp lemma), its source line and the
constants its type and value use. A move changes a proof, never a statement, so a move is safe
exactly when the changed declaration still compiles; its effect is measured exactly by splicing
the recompiled declaration's edges into the graph and recounting the closure.

Subcommands
  graph   dump the graph from the roots                     -> graph.tsv
  rank    candidate detours: library instances / simp lemmas whose removal at the project's
          entry declarations could cut the closure, with the strict (edge-cut) upper bound
  trial   compile each detour in a truncated copy of the entry file, splice, measure exactly
  apply   write all winners into the tree, one attribute line per declaration
  select  after one build with every winner: choose exactly which declarations to keep (no rebuild)
  measure recount the closure from a fresh graph dump and diff two graphs

Everything is driven by a small JSON config:
  {"project": "/path/to/lake/project", "import": "Main", "roots": ["riemannHypothesis"],
   "editable": ["Lib", "New"]}
"editable" lists module prefixes the engine may change (the project's own, or Mathlib's).
"""
import argparse, collections, concurrent.futures as cf, glob, json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ENV = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ.get('PATH', ''))

# ---------------------------------------------------------------- config / graph

def load_cfg(p):
    c = json.load(open(p))
    c.setdefault('editable', [])
    c['project'] = os.path.abspath(os.path.expanduser(c['project']))
    return c

def lean_quote(s): return '"' + s.replace('\\', '\\\\').replace('"', '\\"') + '"'

def write_dump_lean(cfg, out_tsv, path):
    roots = ', '.join('`' + r if re.fullmatch(r'[\w.\']+', r) else '`«' + r + '»' for r in cfg['roots'])
    pref = ', '.join(lean_quote(p) for p in cfg['editable'])
    src = open(os.path.join(HERE, 'Dump.lean.in')).read()
    src = (src.replace('@IMPORT@', cfg['import']).replace('@ROOTS@', roots)
              .replace('@EDITABLE@', pref).replace('@OUT@', lean_quote(out_tsv)))
    open(path, 'w').write(src)

def run_lean(cfg, path, timeout=None):
    r = subprocess.run(['lake', 'env', 'lean', path], cwd=cfg['project'], env=ENV,
                       capture_output=True, text=True, timeout=timeout)
    errs = [l for l in (r.stdout + r.stderr).splitlines() if ': error' in l]
    return r.returncode == 0 and not errs, r.stdout + r.stderr, errs

class Graph:
    """name -> (module, tags, line, deps)"""
    def __init__(self, tsv):
        self.mod, self.tags, self.line, self.g = {}, {}, {}, {}
        for l in open(tsv):
            p = l.rstrip('\n').split('\t')
            if len(p) < 5: continue
            n, m, t, ln, d = p[:5]
            self.mod[n] = m; self.tags[n] = t; self.line[n] = int(ln) if ln != '-' else None
            self.g[n] = d.split() if d else []
        self.roots = [n for n, t in self.tags.items() if 'R' in t]
        for n in list(self.mod):          # an auxiliary constant locates its parent declaration
            q = parent(n)
            if q != n and self.line.get(q) is None and self.line.get(n) is not None:
                self.mod[q] = self.mod[n]; self.line[q] = self.line[n]

    def closure(self, override=None, cut=None):
        g = self.g if not override else {**self.g, **override}
        seen, st = set(), list(self.roots)
        while st:
            n = st.pop()
            if n in seen: continue
            seen.add(n)
            for b in g.get(n, ()):
                if cut and cut(n, b): continue
                st.append(b)
        return seen

def editable(cfg, mod):
    return any(mod == p or mod.startswith(p + '.') for p in cfg['editable'])

# ---------------------------------------------------------------- source location

AUX = re.compile(r'\.(_proof_\d+|match_\d+|_simp_\d+(_\d+)*|eq_\d+|eq_def|_unary|_auxLemma.*|proof_\d+|_sunfold|_cstage\d+)$')
def parent(n):
    while True:
        m = AUX.search(n)
        if not m: return n
        n = n[:m.start()]

def module_file(cfg, mod):
    rel = mod.replace('.', '/') + '.lean'
    for base in [cfg['project'], os.path.join(cfg['project'], 'src')] + \
                sorted(glob.glob(os.path.join(cfg['project'], '.lake/packages/*'))):
        f = os.path.join(base, rel)
        if os.path.exists(f): return f
    return None

KW = (r'(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*'
      r'(?:lemma|theorem|def|abbrev|instance|irreducible_def|structure|class|inductive)')
STOP = re.compile(r"\n(/--|/-!|lemma |theorem |private |protected |instance |noncomputable |def |end |@\[|"
                  r"section |namespace |open |variable |abbrev |attribute |omit |set_option |irreducible_def |"
                  r"example |nonrec |structure |class |inductive |include |#)")

_TEXT = {}
def _read(f):
    if f not in _TEXT: _TEXT[f] = open(f).read()
    return _TEXT[f]

def locate(cfg, G, name):
    """(file, text, offset of the declaration keyword) or None."""
    m = G.mod.get(name)
    if not m or not editable(cfg, m): return None
    f = module_file(cfg, m)
    if not f: return None
    s = _read(f)
    ln = G.line.get(name)
    if ln:
        idx = 0
        for _ in range(ln - 1): idx = s.index('\n', idx) + 1
        mm = re.compile(r'(?m)^(?:@\[[^\]]*\]\s*)*' + KW + r'\b').search(s, idx)
        if mm and mm.start() - idx < 6000: return f, s, mm.start()
        return None
    return None

def decl_span(s, i):
    j = i
    pre = s[:i]
    if pre.rstrip().endswith('-/'):
        d = pre.rfind('/--')
        if d != -1 and pre[d:].count('-/') == 1: j = d
    while True:
        prev = s[:j].rstrip('\n')
        ln = prev[prev.rfind('\n') + 1:]
        if re.match(r'^(open|omit|set_option|attribute|include|variable)\b.*\bin\s*$', ln):
            j = prev.rfind('\n') + 1
        else: break
    m = STOP.search(s, i + 5)
    return j, (m.start() if m else len(s))

def attr_lines(by_kind):
    out = ''
    for kind in ('instance', 'simp'):
        xs = sorted(set(by_kind.get(kind, [])))
        if xs: out += f'attribute [-{kind}] ' + ' '.join(xs) + ' in\n'
    return out

# A recompiled declaration can reach library constants the base graph never reached, and the base
# graph holds no edges for them. Dumping only the file's own constants would count such a constant
# as a leaf and undercount its subtree. So the dump walks everything the file's constants reach;
# lines for constants the base graph already has are ignored on merge (their edges cannot change).
DIRECT = '''
open Lean in
elab "#closure_engine_direct" : command => do
  let env ← Lean.MonadEnv.getEnv
  let h ← IO.FS.Handle.mk {out} .write
  let mut seen : Std.HashSet Name := {{}}
  let mut todo : Array Name := env.constants.map₂.toList.toArray.map (·.1)
  let locals : Std.HashSet Name := Std.HashSet.ofArray todo
  while hh : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let us := ci.getUsedConstantsAsSet.toList
    h.putStrLn ((if locals.contains n then "L" else "E") ++ "\\t" ++ n.toString ++ "\\t" ++
      String.intercalate " " (us.map toString))
    for u in us do
      unless seen.contains u do todo := todo.push u
  h.flush
#closure_engine_direct
'''

def read_splice(dump, G, splice):
    """Merge a direct dump: the file's own constants override, others only fill gaps."""
    for l in open(dump):
        q = l.rstrip('\n').split('\t')
        if len(q) < 2: continue
        tag, n, deps = q[0], q[1], (q[2].split() if len(q) > 2 and q[2] else [])
        if tag == 'L' or n not in G.g: splice[n] = deps

# ---------------------------------------------------------------- commands

def cmd_graph(a):
    cfg = load_cfg(a.config)
    out = os.path.abspath(a.out)
    lean = os.path.join(os.path.dirname(out), '_closure_dump.lean')
    write_dump_lean(cfg, out, lean)
    ok, log, errs = run_lean(cfg, lean)
    print(log.strip().splitlines()[-1] if log.strip() else '')
    if not ok: sys.exit('\n'.join(errs[:10]))

def entries_of(cfg, G, pred, x):
    """editable constants reaching x through non-editable constants only."""
    seen, st, ent = {x}, [x], set()
    while st:
        n = st.pop()
        for p in pred.get(n, ()):
            if p in seen: continue
            seen.add(p)
            if editable(cfg, G.mod.get(p, '?')): ent.add(parent(p))
            else: st.append(p)
    return ent

def cmd_rank(a):
    cfg = load_cfg(a.config); G = Graph(a.graph)
    names = list(G.g); idx = {n: i for i, n in enumerate(names)}
    adj = [[idx[b] for b in G.g[n] if b in idx] for n in names]
    ed = [editable(cfg, G.mod.get(n, '?')) for n in names]
    roots = [idx[r] for r in G.roots]
    def reach(cut_target=None):
        seen = bytearray(len(names)); st = list(roots); k = 0
        while st:
            v = st.pop()
            if seen[v]: continue
            seen[v] = 1; k += 1
            for w in adj[v]:
                if w == cut_target and ed[v]: continue
                if not seen[w]: st.append(w)
        return k
    base = reach()
    pred = collections.defaultdict(set)
    for v, ws in enumerate(adj):
        for w in ws: pred[w].add(v)
    kinds = set(a.kinds.split(','))
    located = {}
    def loc_ok(e):
        if e not in located: located[e] = locate(cfg, G, e) is not None
        return located[e]
    rows = []; cands = []
    for x in names:
        t = G.tags.get(x, '')
        kind = 'instance' if 'I' in t else 'simp' if 'S' in t else None
        if kind in kinds: cands.append((x, kind))
    print(f"{len(cands)} tagged constants in the closure", flush=True)
    for k, (x, kind) in enumerate(cands):
        xi = idx[x]; seen = {xi}; st = [xi]; ent = set(); over = False
        while st and not over:
            v = st.pop()
            for p in pred.get(v, ()):
                if p in seen: continue
                seen.add(p)
                if ed[p]:
                    ent.add(parent(names[p]))
                    if len(ent) > a.max_entries: over = True; break
                else: st.append(p)
        if over or not ent or not all(loc_ok(e) for e in ent): continue
        gain = base - reach(xi)
        if gain >= a.min_gain: rows.append((gain, kind, x, sorted(ent)))
        if k % 2000 == 0: print(f"  {k}/{len(cands)} kept {len(rows)}", flush=True)
    rows.sort(key=lambda r: -r[0])
    with open(a.out, 'w') as f:
        for gain, kind, x, ent in rows: f.write(f"{gain}\t{kind}\t{x}\t{' '.join(ent)}\n")
    print(f"{len(rows)} candidates, bound total {sum(r[0] for r in rows)}")

def trial(cfg, graph_path, work, kind, x, entries, tag):
    G = Graph(graph_path); base = G.closure()
    byfile = collections.defaultdict(list)
    for e in entries:
        L = locate(cfg, G, e)
        if L is None: return {'X': x, 'kind': kind, 'status': 'unlocated', 'who': e}
        byfile[L[0]].append(L)
    splice = {}
    for fi, (f, locs) in enumerate(byfile.items()):
        s = locs[0][1]
        spans = sorted(decl_span(s, i) for _, _, i in locs)
        body = s[:max(e for _, e in spans)] + '\n'
        for j, _ in sorted(spans, reverse=True):
            body = body[:j] + attr_lines({kind: [x]}) + body[j:]
        out = os.path.join(work, f'{tag}_{fi}.lean'); dump = out[:-5] + '.edges'
        open(out, 'w').write(body + DIRECT.format(out=lean_quote(dump)))
        try: ok, _, errs = run_lean(cfg, out, timeout=900)
        except subprocess.TimeoutExpired: ok, errs = False, ['timeout']
        if not ok:
            for q in (out, dump):
                try: os.remove(q)
                except OSError: pass
            return {'X': x, 'kind': kind, 'status': 'fail', 'err': ' | '.join(errs[:2])[:300]}
        read_splice(dump, G, splice)
        for q in (out, dump):            # a full-reach dump can be 100 MB; keep disk bounded
            try: os.remove(q)
            except OSError: pass
    c = G.closure(override=splice)
    return {'X': x, 'kind': kind, 'status': 'ok', 'delta': len(c) - len(base),
            'removed': len(base - c), 'added': len(c - base), 'entries': sorted(entries)}

def cmd_trial(a):
    cfg = load_cfg(a.config); work = os.path.abspath(a.work); os.makedirs(work, exist_ok=True)
    rows = [l.rstrip('\n').split('\t') for l in open(a.cands)][:a.limit]
    done = set()
    if os.path.exists(a.out):
        done = {json.loads(l)['X'] for l in open(a.out)}
    todo = [r for r in rows if r[2] not in done]
    with cf.ProcessPoolExecutor(a.jobs) as ex:
        futs = {ex.submit(trial, cfg, os.path.abspath(a.graph), work, r[1], r[2], r[3].split(), f't{k}'): r
                for k, r in enumerate(todo)}
        for fu in cf.as_completed(futs):
            try: res = fu.result()
            except Exception as e: res = {'X': futs[fu][2], 'status': 'exc', 'err': str(e)[:200]}
            with open(a.out, 'a') as fo: fo.write(json.dumps(res) + '\n')
            print(json.dumps(res)[:240], flush=True)

def cmd_apply(a):
    cfg = load_cfg(a.config); G = Graph(a.graph)
    wins = [json.loads(l) for l in open(a.results)]
    wins = [w for w in wins if w.get('status') == 'ok' and w['delta'] <= -a.min_gain]
    keep = set(json.load(open(a.only))) if a.only else None
    bydecl = collections.defaultdict(lambda: collections.defaultdict(list))
    for w in wins:
        for e in w['entries']:
            if keep is None or e in keep: bydecl[e][w['kind']].append(w['X'])
    byfile = collections.defaultdict(list)
    for d, ks in bydecl.items():
        L = locate(cfg, G, d)
        if L: byfile[L[0]].append((L[2], ks))
    for f, items in byfile.items():
        s = open(f).read()
        for i, ks in sorted(items, key=lambda t: -t[0]):
            j, _ = decl_span(s, i); s = s[:j] + attr_lines(ks) + s[j:]
        open(f, 'w').write(s)
        _TEXT.pop(f, None)  # keep the read cache in step with the file just written
    print(f"{len(wins)} winners into {len(bydecl)} declarations in {len(byfile)} files")
    for f in byfile: print(f)

def cmd_select(a):
    """Exact choice of which changed declarations to keep, with no recompilation.

    A declaration's edges depend only on its own proof, so with one graph from before and one from
    after a build that changed declarations D, the graph of any subset of D is the union of the two
    with each d in D taking its before- or after-edges. Every subset is measured exactly by a
    closure count; greedy backward elimination then forward re-addition picks the subset."""
    cfg = load_cfg(a.config)
    B, A = Graph(a.before), Graph(a.after)
    decls = sorted({e for w in map(json.loads, open(a.results)) if w.get('status') == 'ok' for e in w['entries']})
    own = {d: {} for d in decls}; old = {d: {} for d in decls}
    for G, tgt in ((A, own), (B, old)):
        for n, v in G.g.items():
            q = parent(n)
            if q in tgt: tgt[q][n] = v
    base = {**B.g, **A.g}
    for d in decls:
        for n in list(own[d]) + list(old[d]): base.pop(n, None)
    roots = A.roots or B.roots
    def count(keep):
        g = dict(base)
        for d in decls: g.update(own[d] if d in keep else old[d])
        seen, st = set(), list(roots)
        while st:
            n = st.pop()
            if n in seen: continue
            seen.add(n); st += g.get(n, ())
        return len(seen)
    cur = set(decls); best = count(cur)
    print('none', count(set()), 'all', best)
    while cur:
        v, d = min((count(cur - {d}), d) for d in cur)
        if v >= best: break
        cur.discard(d); best = v; print('drop', d, best)
    for d in sorted(set(decls) - cur):
        v = count(cur | {d})
        if v < best: cur.add(d); best = v; print('readd', d, best)
    json.dump(sorted(cur), open(a.out, 'w'), indent=0)
    print('keep', len(cur), 'of', len(decls), 'closure', best)

def cmd_measure(a):
    cfg = load_cfg(a.config)
    A = Graph(a.graph); ca = A.closure()
    print('closure', len(ca))
    if a.before:
        B = Graph(a.before); cb = B.closure()
        print('before', len(cb), 'delta', len(ca) - len(cb), 'removed', len(cb - ca), 'added', len(ca - cb))
        if a.receipts:
            open(a.receipts + '_removed', 'w').write('\n'.join(sorted(cb - ca)) + '\n')
            open(a.receipts + '_added', 'w').write('\n'.join(sorted(ca - cb)) + '\n')

def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sp = p.add_subparsers(dest='cmd', required=True)
    q = sp.add_parser('graph'); q.add_argument('config'); q.add_argument('--out', default='graph.tsv'); q.set_defaults(f=cmd_graph)
    q = sp.add_parser('rank'); q.add_argument('config'); q.add_argument('graph'); q.add_argument('--out', default='cands.tsv')
    q.add_argument('--kinds', default='instance,simp'); q.add_argument('--min-gain', type=int, default=5)
    q.add_argument('--max-entries', type=int, default=6); q.set_defaults(f=cmd_rank)
    q = sp.add_parser('trial'); q.add_argument('config'); q.add_argument('graph'); q.add_argument('cands')
    q.add_argument('--out', default='results.jsonl'); q.add_argument('--work', default='work')
    q.add_argument('--limit', type=int, default=10**9); q.add_argument('--jobs', type=int, default=3); q.set_defaults(f=cmd_trial)
    q = sp.add_parser('apply'); q.add_argument('config'); q.add_argument('graph'); q.add_argument('results')
    q.add_argument('--min-gain', type=int, default=1); q.add_argument('--only', help='keep.json from select')
    q.set_defaults(f=cmd_apply)
    q = sp.add_parser('select'); q.add_argument('config'); q.add_argument('before'); q.add_argument('after')
    q.add_argument('results'); q.add_argument('--out', default='keep.json'); q.set_defaults(f=cmd_select)
    q = sp.add_parser('measure'); q.add_argument('config'); q.add_argument('graph'); q.add_argument('--before')
    q.add_argument('--receipts'); q.set_defaults(f=cmd_measure)
    a = p.parse_args(); a.f(a)

if __name__ == '__main__': main()
