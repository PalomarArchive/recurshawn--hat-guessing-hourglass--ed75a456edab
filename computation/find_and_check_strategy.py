import itertools, json, sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from hatgen import G
name=sys.argv[1]; q=int(sys.argv[2]); mult=tuple(int(x) for x in sys.argv[3:])
E=G[name]; adj=lambda a,b:(a,b) in E or (b,a) in E
nb=[[u for u in range(5) if adj(u,v)] for v in range(5)]
grp=[(a,t) for a in (1,)+mult for t in range(q)]
pool=IDPool(); sl=Cadical153()
def canon(v,vw,c):
    best=None
    for a,t in grp:
        k=(tuple((a*x+t)%q for x in vw),(a*c+t)%q)
        if best is None or k<best: best=k
    return pool.id((v,)+best)
for col in itertools.product(range(q),repeat=5):
    if col[0]!=0 or any(col[a]==col[b] for a,b in E): continue
    sl.add_clause([canon(v,tuple(col[u] for u in nb[v]),col[v]) for v in range(5)])
for v in range(5):
    for vw in itertools.product(range(q),repeat=len(nb[v])):
        lits=sorted(set(canon(v,vw,c) for c in range(q) if c not in vw))
        for e in CardEnc.atmost(lits,1,vpool=pool,encoding=EncType.seqcounter).clauses: sl.add_clause(e)
assert sl.solve(); M=set(x for x in sl.get_model() if x>0)
tab=[]
for v in range(5):
    T=[]
    for vw in itertools.product(range(q),repeat=len(nb[v])):
        g=[c for c in range(q) if c not in vw and canon(v,vw,c) in M]
        T.append(g[0] if g else 0)
    tab.append(T)
def guess(v,col):
    i=0
    for u in nb[v]: i=i*q+col[u]
    return tab[v][i]
bad=0; tot=0
for col in itertools.product(range(q),repeat=5):
    if any(col[a]==col[b] for a,b in E): continue
    tot+=1
    if not any(guess(v,col)==col[v] for v in range(5)): bad+=1
print(name,q,'colourings',tot,'losing',bad)
json.dump({'q':q,'nb':nb,'tab':tab},open(f'{name}_{q}_tab.json','w'))
