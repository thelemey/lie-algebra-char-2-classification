"""The affine constraints on squares in note 256. Python 3, no -O."""
from centres59 import (build, verify, family, check, linear, cocycles, mul, inv,
                       addto, bracket, coords, combine, evaluate, matrix, rank,
                       Rows, mm, plus, inverse, reduce, xor, combinations)

def dot(x,y):
    return reduce(xor,(mul[a][b] for a,b in zip(x,y)),0)

def mv(B,x):
    return [dot(row,x) for row in B]

def sqrt(a):
    return mul[mul[a][a]][mul[a][a]]

def verify_rows(tab,tor,img,info,bas,rows):
    get=coords(tor)
    for i,(vs,Bi,D) in enumerate(info,1):
        j=next(a for a in range(1,8) if i!=a)
        k=next(a for a in range(1,8) if a not in {i,j,i^j})
        B=inverse(Bi)
        C=[[evaluate(k,get(bracket(tab,x,y))) for y in vs] for x in vs]
        assert mm(Bi,C)==D
        d=sqrt(mm(D,D)[0][0])
        N=plus(D,[[d*int(a==b) for b in range(8)] for a in range(8)])
        assert rank(dict(enumerate(r)) for r in N)==4
        assert not any(map(any,mm(N,N)))
        # Every representative and every internal correction satisfy B(Mx,Nx)=0.
        for z in bas:
            P=mm(matrix(z,vs),N)
            assert all(P[a][a]==0 for a in range(8))
            assert all(P[a][b]==P[b][a] for a,b in combinations(range(8),2))
        h=next(t for t in (dict(enumerate([u,v,w])) for u in range(8)
                           for v in range(8) for w in range(8))
               if (evaluate(i,t),evaluate(j,t),evaluate(k,t))==(0,1,d))
        H=combine(h,tor)
        hsq={p:mul[c][c] for p,c in h.items()}
        for col in zip(*N):
            y=combine(dict(enumerate(col)),vs)
            v=img[j][0]
            sqv=bracket(tab,y,bracket(tab,y,v))
            ix=next(iter(v))
            q=mul[inv[v[ix]]][sqv.get(ix,0)]
            # Verify y^[2] = q h^[2] by action on all weight vectors.
            for a,xs in img.items():
                c=mul[q][evaluate(a,hsq)]
                for x in xs:
                    w=bracket(tab,y,bracket(tab,y,x))
                    addto(w,x,c)
                    assert not w
            r=y.copy()
            addto(r,H,sqrt(q))
            rows.insert(r)

def compute():
    tab=build()
    verify(tab)
    fam=list(family(tab))[:6]
    data=[list(check(tab,*t)) for t in fam]
    bas=linear(tab,cocycles(tab),data)
    rows=Rows()
    ranks=[]
    for t,info in zip(fam,data):
        verify_rows(tab,*t,info,bas,rows)
        ranks.append(len(rows))
    print("ranks of the homogeneous constraints",ranks)
    print("free coordinates",sorted(set(range(59))-set(rows.pivots)))
    assert len(rows)==51
    assert rank(bracket(tab,x,y) for x,y in combinations(rows.pivots.values(),2))==51
    for x,y in combinations(list(rows.pivots.values()),2):
        assert not rows.insert(bracket(tab,x,y))
    return tab,rows

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    compute()
