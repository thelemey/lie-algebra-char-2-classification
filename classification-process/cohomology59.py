"""Relative cochain calculation for notes 212 and 213, over F8.

Uses only the graded table and the sparse arithmetic of model59.
The file correction59.txt is not read by the dimension calculation.
"""
from itertools import combinations
from pathlib import Path
from graded59 import Table, Eight, weight, degree
from model59 import Rows, mul

mu=Table(Eight).ad
X=range(3,59)
targets={(w,d):[i for i in range(59) if (weight[i],degree[i])==(w,d)]
         for w in range(8) for d in range(-2,3)}

def outputs(i,j,d):
    return targets.get((weight[i]^weight[j],degree[i]+degree[j]+d),())

def cochains(d):
    return [(i,j,k) for i,j in combinations(X,2) for k in outputs(i,j,d)]

def differential(vs,d):
    pos={(a,b,k):n for n,(i,j,k) in enumerate(vs) for a,b in [(i,j),(j,i)]}
    rows=Rows()
    for i,j,k in combinations(X,3):
        if (weight[i]^weight[j]^weight[k],degree[i]+degree[j]+degree[k]+d) not in targets:
            continue
        equations={}
        for a,b,c in [(i,j,k),(j,k,i),(k,i,j)]:
            # mu(C(a,b),c)
            for u in outputs(a,b,d):
                col=pos[a,b,u]
                for v,f in mu[u][c].items():
                    r=equations.setdefault(v,{})
                    r[col]=r.get(col,0)^f
            # C(mu(a,b),c)
            for u,f in mu[a][b].items():
                if u<3 or u==c:
                    continue
                for v in outputs(u,c,d):
                    col=pos[u,c,v]
                    r=equations.setdefault(v,{})
                    r[col]=r.get(col,0)^f
        for r in equations.values():
            rows.insert(r)
    return rows

def boundaries(vs,d):
    maps=[(i,u) for i in X for u in X if weight[i]==weight[u]
          and degree[u]==degree[i]+d]
    rows=Rows()
    piv=[]
    for n,(a,b,k) in enumerate(vs):
        r={}
        for p,(i,u) in enumerate(maps):
            c=0
            if a==i: c^=mu[u][b].get(k,0)
            if b==i: c^=mu[a][u].get(k,0)
            if k==u: c^=mu[a][b].get(i,0)
            if c: r[p]=c
        if rows.insert(r):
            piv.append(n)
    return len(maps),piv

def run():
    print("degree C1 C2 rank(d1) rank(d2) dim(H2)")
    for d,expected in [(2,(100,2763,95,2663,5)),
                       (4,(3,342,3,339,0)),(6,(0,3,0,3,0))]:
        vs=cochains(d)
        rows=differential(vs,d)
        dim1,indices=boundaries(vs,d)
        result=dim1,len(vs),len(indices),len(rows),len(vs)-len(indices)-len(rows)
        print(d,*result,flush=True)
        assert result==expected
        if d!=2:
            continue
        # Kill the boundary freedom by zeroing a full set of coordinates.
        for n in indices:
            assert rows.insert({n:1})
        free=sorted(set(range(len(vs)))-set(rows.pivots))
        assert free==[5,30,31,35,41]
        # Set the first free variable to one, the other four to zero.
        vec={free[0]:1}
        for n,row in sorted(rows.pivots.items()):
            v=0
            for j,c in row.items():
                if j!=n: v^=mul[c][vec.get(j,0)]
            if v: vec[n]=v
        text=''.join('%d %d %d %d\n'%(*vs[n],v) for n,v in sorted(vec.items()))
        assert text==Path(__file__).with_name('correction59.txt').read_text()
        print("Reconstructed",len(vec),"coefficients of the correction",flush=True)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    run()
