import sys, json, collections, os
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', '..'))
import closure as C
cfg = C.load_cfg('cfg.json'); G = C.Graph('graph.tsv'); base = G.closure()
W = [json.loads(l) for l in open('results.jsonl')]
W = [w for w in W if w['status'] == 'ok' and w['delta'] < 0]
bydecl = collections.defaultdict(lambda: collections.defaultdict(list))
for w in W:
    for e in w['entries']: bydecl[e][w['kind']].append(w['X'])
byfile = collections.defaultdict(list)
for d, ks in bydecl.items():
    f, s, i = C.locate(cfg, G, d); byfile[f].append((i, ks, d))
os.makedirs('combo', exist_ok=True); splice = {}; out_patch = []
for k, (f, items) in enumerate(byfile.items()):
    s = open(f).read(); spans = [(C.decl_span(s, i), ks) for i, ks, _ in items]
    body = s[:max(e for (_, e), _ in spans)] + '\n'
    full = s
    for (j, _), ks in sorted(spans, key=lambda t: -t[0][0]):
        body = body[:j] + C.attr_lines(ks) + body[j:]; full = full[:j] + C.attr_lines(ks) + full[j:]
    p = f'combo/c{k}.lean'; dump = os.path.abspath(p[:-5] + '.edges')
    open(p, 'w').write(body + C.DIRECT.format(out=C.lean_quote(dump)))
    ok, _, errs = C.run_lean(cfg, os.path.abspath(p), timeout=1800)
    print(f.split('Mathlib/')[-1], ok, errs[:1], flush=True)
    if not ok: sys.exit(1)
    C.read_splice(dump, G, splice)
    rel = 'Mathlib/' + f.split('/Mathlib/', 1)[1]
    open(f'combo/c{k}.new', 'w').write(full); out_patch.append((rel, f, f'combo/c{k}.new'))
c = G.closure(override=splice)
print('combined', len(base), '->', len(c), 'removed', len(base - c), 'added', len(c - base))
json.dump(out_patch, open('combo/files.json', 'w'))
open('combo_removed.txt','w').write('\n'.join(sorted(base-c))+'\n'); open('combo_added.txt','w').write('\n'.join(sorted(c-base))+'\n')
