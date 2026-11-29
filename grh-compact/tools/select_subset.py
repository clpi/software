import json,re,sys
S=sys.argv[1] if len(sys.argv)>1 else '.'  # holds edges_full_c32.tsv, edges_full_c33.tsv, eng/winners.json
AUX=re.compile(r'\.(_proof_\d+|match_\d+|_simp_\d+(_\d+)*|eq_\d+|eq_def|_unary|_auxLemma.*|proof_\d+)$')
def parent(n):
    while True:
        m=AUX.search(n)
        if not m: return n
        n=n[:m.start()]
def load(f):
    g={}
    for l in open(f):
        p=l.rstrip('\n').split('\t'); g[p[0]]=p[2].split() if len(p)>2 and p[2] else []
    return g
g32=load(S+'/edges_full_c32.tsv'); g33=load(S+'/edges_full_c33.tsv')
W=json.load(open(S+'/eng/winners.json'))
decls=sorted({parent(e) for w in W for e in w['entries']})
own={d:{} for d in decls}; old={d:{} for d in decls}
for n,v in g33.items():
    p=parent(n)
    if p in own: own[p][n]=v
for n,v in g32.items():
    p=parent(n)
    if p in old: old[p][n]=v
base={**g32, **g33}
for d in decls:
    for n in own[d]: base.pop(n,None)
    for n in old[d]: base.pop(n,None)
def clo(S_):
    g=dict(base)
    for d in decls: g.update(own[d] if d in S_ else old[d])
    seen=set();st=['riemannHypothesis']
    while st:
        n=st.pop()
        if n in seen: continue
        seen.add(n); st+=g.get(n,[])
    return len(seen)
full=set(decls)
print('none',clo(set()),'all',clo(full))
# each alone
for d in decls: print('alone', clo({d})-clo(set()), d)
# greedy backward elimination
cur=set(full); best=clo(cur)
while True:
    cand=[(clo(cur-{d}),d) for d in cur]
    v,d=min(cand)
    if v<best: cur.discard(d); best=v; print('drop',d,best)
    else: break
# forward add check
for d in sorted(full-cur):
    v=clo(cur|{d})
    if v<best: cur.add(d); best=v; print('readd',d,best)
print('keep',len(cur),'closure',best)
json.dump(sorted(cur),open(S+'/eng/keep33.json','w'))
