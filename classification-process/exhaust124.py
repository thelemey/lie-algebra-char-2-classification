"""Note 264. Normalization of the negative point and exhaustion of dimension 64.
Uses negative124.py, model124.py, orbit262.py, ordinary262.py and graded59_257.txt.
"""
from functools import lru_cache, reduce
from operator import xor
from negative124 import F, squares, induce, null
from model124 import I, std, mul, add, put, rank, combine, bracket, combinations
from orbit262 import correction
from ordinary262 import D

H = range(7,22)
U,R,S = range(22,38),range(38,53),range(53,59)
V = range(1,7)
N = [13,12,19,18,21,20]
P = [10,11,14,15,16,17]

def square(x):
    v={}
    for i,c in x.items():
        add(v,squares[i],mul[c][c])
        for j,d in x.items():
            if j>i and F[i][j]:
                add(v,F[i][j],mul[c][d])
    return v

def normalize():
    # Degree <=4; 0 is automatic.
    for j in (11,18,26,-1):
        for u in range(1,5):
            f=[]
            for i in I:
                v={i:1}
                if j==-1:
                    add(v,{k:c for k,c in D.get(i,{}).items() if k<59},u)
                else:
                    add(v,F[j][i],u)
                    add(v,correction.get(j,{}).get(i,{}),mul[u][u])
                f.append(v)
            for i,k in combinations(I,2):
                assert combine(F[i][k],f)==bracket(F,f[i],f[k])
            for i in I:
                # The four families are involutions.
                assert combine(f[i],f)==std[i]
                d=square(f[i])
                add(d,combine(squares[i],f))
                expected={}
                if j==26 and i==0:
                    expected={59:mul[u][u]}
                if j==-1 and i==4:
                    expected={59:mul[7][u]}
                assert d==expected
                for l in (0,2,3,4):
                    shift=u if (j,i,l) in ((11,2,4),(18,3,4)) else 0
                    assert f[i].get(l,0)==(int(i==l)^shift)
    print("All four changes of restricted structure: OK")

def span(rows):
    p={}
    for x in rows:
        put(p,x)
    return list(p.values())

def reduce_pivots(p,r):
    r=r.copy()
    for i in sorted(p,reverse=True):
        if i in r:
            add(r,p[i],r[i])
    return r

def triangular():
    assert all(not F[i][j] for i in (7,8,9) for j in (7,8,9))
    for part in (N,P):
        assert all(not squares[i] for i in part)
        assert all(set(F[i][j])<=set(part) for i in part for j in part)
        assert all(set(F[i][j])<={j} for i in (7,8,9) for j in part)
        v=[std[i] for i in part]
        for _ in range(4):
            v=span(combine(x,F[i]) for x in v for i in part)
            assert all(len(x)==1 for x in v)
        assert not v
    for i in H:
        assert reduce(xor,(F[i][j].get(j,0) for j in range(7)),0)==0

def induced(negative, algebra, top):
    # Ordered restricted PBW products followed by a top-module vector.
    n=len(next(iter(top.values())))
    pos={x:j for j,x in enumerate(negative)}
    @lru_cache(None)
    def act(i,w):
        if i==59:
            return {w:1}
        mask,v=divmod(w,n)
        first=(mask&-mask).bit_length()-1 if mask else 60
        if pos.get(i,61)<first:
            return {w+n*(1<<pos[i]):1}
        if not mask:
            return top[i][v] if i in top else {}
        j=negative[first]
        u=w-n*(1<<first)
        r={}
        if i==j:
            for h,c in squares[i].items():
                add(r,act(h,u),c)
        else:
            for h,c in F[i][j].items():
                add(r,act(h,u),c)
            for h,c in act(i,u).items():
                add(r,act(j,h),c)
        return r
    return {i:[act(i,w) for w in range(n<<len(negative))] for i in algebra}

def simple_H(lam):
    top={7+i:[{0:c} if c else {}] for i,c in enumerate(lam)}
    m=induced(N,H,top)
    # Generate the dual orbit of the functional on the empty monomial.
    cols=[{0:1}]
    p={}
    put(p,cols[0])
    for f in cols:
        for i in H:
            x={}
            for j,w in enumerate(m[i]):
                v=reduce(xor,(mul[c][f.get(k,0)] for k,c in w.items()),0)
                if v:
                    x[j]=v
            if put(p,x):
                cols.append(x)
    def project(w):
        return {i:reduce(xor,(mul[c][f.get(j,0)]for j,c in w.items()),0)
                for i,f in enumerate(cols)}
    b=[]
    q={}
    for i in range(64):
        row={j:c for j,c in project({i:1}).items() if c}
        if reduce_pivots(q,row) and any(k>=0 for k in reduce_pivots(q,row)):
            assert put(q,{**row,-1-len(b):1})
            b.append(i)
        if len(b)==len(cols):
            break
    assert len(b)==len(cols)
    def get(x):
        r=reduce_pivots(q,{j:c for j,c in project(x).items()if c})
        assert all(k<0 for k in r)
        return {-1-k:c for k,c in r.items()}
    return {i:[get(m[i][j]) for j in b] for i in H}

def level_one(m):
    p={}
    for v in V:
        for t in range(len(m[7])):
            x={}
            for i in U:
                for a,c in F[i][v].items():
                    add(x,{(i,k):b for k,b in m[a][t].items()},c)
            put(p,x)
    return len(p)

def level_two(M,n):
    p={}
    for t in range(n):
        for mask in [1]+[(1<<i)+(1<<j) for i,j in combinations(V,2)]:
            w=mask*n+t
            row={}
            for i in R:
                for j,c in M[i][w].items():
                    assert j<n
                    row[i,j]=c
            for i in U:
                for j in U:
                    for k,v in combine(M[i][w],M[j]).items():
                        assert k<n
                        row[i,j,k]=v
            put(p,row)
    return len(p)

def coinvariants(M):
    p={}
    n=len(M[0])
    for i in range(22,59):
        for w in M[i]:
            put(p,w)
    b=[j for j in range(n)if j not in p]
    def red(w):
        return {b.index(i):c for i,c in reduce_pivots(p,w).items()}
    return {i:[red(M[i][j])for j in b] for i in H}

def pairings(m,n):
    p={}
    for i in H:
        for j,r in enumerate(m[i]):
            for h,s in enumerate(n[i]):
                a={(u,h):c for u,c in r.items()}
                add(a,{(j,v):c for v,c in s.items()})
                put(p,a)
    return len(m[7])*len(n[7])-len(p)

def exhaust():
    small={}
    tri=[]
    for a in range(8):
        for b in range(2):
            if mul[a][a]!=mul[3][a]^mul[2][b]:
                continue
            for c in range(2):
                lam=(a,b,c)
                m=simple_H(lam)
                n=len(m[7])
                one=level_one(m)
                two=None
                if n+one<=64:
                    M=induced(range(7),I,m)
                    two=level_two(M,n)
                    if n+one+two<=64:
                        small[lam]=(m,coinvariants(M))
                tri.append((n,one,two))
                print(lam, n, one, two)
    assert tri==[(1,0,0),(14,70,None),(6,35,90),(64,384,None),
                 (1,6,15),(14,84,None),(6,15,16),(64,384,None)]
    assert list(small)==[(0,0,0),(2,1,0),(3,0,0)]
    assert [len(c[7]) for m,c in small.values()]==[8,10,8]
    table=[[pairings(c,n) for n,_ in small.values()]for _,c in small.values()]
    print("Invariant pairings",table)
    assert table==[[1,0,0],[0,1,1],[0,1,0]]

def singular():
    # Simultaneous kernel of G_{>0}, N_+, e_7+3I, e_8, e_9.
    M=induce()
    piv={}
    for i in list(range(22,59))+P+[7,8,9]:
        rows=[{} for _ in range(128)]
        for j,col in enumerate(M[i]):
            for h,c in col.items():
                rows[h][j]=c
            if i==7:
                add(rows[j],{j:3})
        for row in rows:
            put(piv,row)
    assert len(piv)==127
    v,=null(piv,128)
    add(v,{26:1,34:2,44:1,82:3,100:3},v[26])
    assert not v
    print("Unique singular line of weight (3,0,0): OK")

if __name__=="__main__":
    normalize()
    triangular()
    exhaust()
    singular()
