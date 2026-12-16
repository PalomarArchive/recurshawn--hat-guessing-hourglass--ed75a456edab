import itertools, sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
G={
 'C5':[(0,1),(1,2),(2,3),(3,4),(4,0)],
 'House':[(0,1),(1,2),(2,3),(3,0),(0,4),(1,4)],
 'Hourglass':[(0,1),(1,2),(2,0),(2,3),(3,4),(4,2)],
 'B23':[(0,1)]+[(i,j) for i in (0,1) for j in (2,3,4)],
 'Fan5':[(0,1),(1,2),(2,3)]+[(4,j) for j in range(4)],
 'W4':[(0,1),(1,2),(2,3),(3,0)]+[(4,j) for j in range(4)],
 'K5e':[(i,j) for i in range(5) for j in range(i+1,5) if (i,j)!=(0,1)],
}
def win(name,q,tl=None):
    E=G[name]; nb=[sorted(set([b for a,b in E if a==v]+[a for a,b in E if b==v])) for v in range(5)]
    pool=IDPool(); sl=Cadical153(); views=[set() for _ in range(5)]
    for col in itertools.product(range(q),repeat=5):
        if any(col[a]==col[b] for a,b in E): continue
        cl=[]
        for v in range(5):
            vw=tuple(col[u] for u in nb[v]); views[v].add(vw)
            cl.append(pool.id((v,vw,col[v])))
        sl.add_clause(cl)
    for v in range(5):
        for vw in views[v]:
            lits=[pool.id((v,vw,c)) for c in range(q) if c not in vw]
            for e in CardEnc.atmost(lits,1,vpool=pool,encoding=EncType.seqcounter).clauses: sl.add_clause(e)
    t=time.time(); r=sl.solve(); return r, round(time.time()-t,1)
if __name__=='__main__':
    name=sys.argv[1]; q=int(sys.argv[2]); print(name,q,win(name,q),flush=True)
