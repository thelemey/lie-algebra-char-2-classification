#!/usr/bin/env python3
"""Note 94. Two ordinary models of dimension thirty with an embedded psl4."""
from check_psl4_modules import (bits, add, mv, mm, plus, insert, br, kernel, candidate)
from functools import lru_cache
from itertools import product, combinations

if not __debug__:
    raise RuntimeError("Run without -O")

def forms(m,sk=True):
    n=len(m[0])
    pairs=list(combinations(range(n),2)) if sk else list(product(range(n),repeat=2))
    def b(i,j):return 0 if i==j and sk else 1<<pairs.index((min(i,j),max(i,j)) if sk else (i,j))
    p={}
    for a in m:
        for i,j in product(range(n),repeat=2):
            insert(p,add(b(t,j) for t in bits(a[i]))^add(b(i,t) for t in bits(a[j])))
    def vec(t):
        v=1<<t
        for k in sorted(p):
            if (v&p[k][0]).bit_count()%2:v^=1<<k
        return [tuple(1 if v&b(i,j) else 0 for j in range(n)) for i in range(n)]
    return [vec(t) for t in range(len(pairs)) if t not in p]
def extension(m,g):
    n=len(m[0]);f=[[0]*n for _ in range(n)]
    du=[*range(6,12),*range(6),13,12]
    for i,j in product(range(n),repeat=2):
        f[i][j]=sum( add(g[t][j] for t in bits(m[k][i]))<<s for s,k in enumerate(du))
    assert all(f[i][j]==f[j][i] and f[i][i]==0 for i,j in product(range(n),repeat=2))
    def act(i,j,k):return add(m[t][k] for t in bits(f[i][j]))
    return f, sum((act(i,j,k)^act(j,k,i)^act(k,i,j))!=0 for i,j,k in combinations(range(n),3))
def square_data(m,g,f):
    n=len(m[0])
    adj=[]
    for i in range(14):
        adj.append(tuple(x&16383 for x in br[i][:14])+tuple(x<<14 for x in m[i]))
    for j in range(n):
        adj.append(tuple(a[j]<<14 for a in m[:14])+tuple(f[j]))
    p={}
    def pack(a):return sum(x<<(i*32) for i,x in enumerate(a))
    pi=tuple([0]*14+[1<<(i+14) for i in range(n)])
    for i,a in enumerate(adj+[pi]):assert insert(p,pack(a),1<<i)[0]
    sq=[]
    for i,a in enumerate(adj):
        flag,v=insert(p,pack(mm(a,a)))
        assert not flag,i
        sq.append(v)
    ell=sum(1<<i for i,v in enumerate(sq) if v>>30)
    B=[1<<i for i in [*range(6,12),*range(6),13,12]]+[sum(x<<(t+14) for t,x in enumerate(row)) for row in g]
    d={}
    for i,x in enumerate(B):assert insert(d,x,1<<i)[0]
    u=insert(d,ell)[1]
    op=tuple(mv(z,u) for z in zip(*adj))
    return adj,pi,u,sq
neg=(1,3,4,5)
def induced(A):
    @lru_cache(None)
    def act(a,v):
        if not v:
            if a in neg:return 1<<(1<<neg.index(a))
            return 1 if a==13 and A else 0
        j=(v&-v).bit_length()-1
        b=neg[j]
        r=v^(1<<j)
        return add(act(t,r) for t in bits(br[a][b]))^add(1<<(t|(1<<j)) for t in bits(act(a,r)) if not t>>j&1)
    return [tuple(act(a,v) for v in range(16)) for a in range(15)]
g=[[int(i+j==15) for j in range(16)] for i in range(16)]
def sd(m,g,f):
    adj=[]
    for i in range(14):
        adj.append(tuple(x&16383 for x in br[i][:14])+tuple(x<<14 for x in m[i]))
    for j in range(16):
        adj.append(tuple(a[j]<<14 for a in m[:14])+tuple(f[j]))
    return adj
def mul(A,B):
    r=0
    while B:
        if B&1:r^=A
        A<<=1; B>>=1
    return r
def polys(u,v):
    return [int(bool(u>>i&1))^(2*int(bool(v>>i&1))) for i in range(30)]

def check_table(ad):
    n=len(ad)
    for i,j in product(range(n),repeat=2):
        assert ad[i][j]==ad[j][i] and (i!=j or not ad[i][j])
    for i,j,k in combinations(range(n),3):
        assert mv(ad[i],ad[j][k]) ^ mv(ad[j],ad[k][i]) ^ mv(ad[k],ad[i][j]) == 0

def check_form(m,g):
    rows=[sum(x<<j for j,x in enumerate(r)) for r in g]
    assert not kernel(rows)
    for a in m:
        for i,j in product(range(16),repeat=2):
            assert ((a[i]&rows[j]).bit_count()^(a[j]&rows[i]).bit_count())%2==0

def nil_model():
    m=candidate(1)
    G,=forms(m)
    check_form(m,G)
    f,r=extension(m,G)
    assert not r
    ad,pi,u,sq=square_data(m,G,f)
    check_table(ad)
    image=[mv(a,u) for a in ad]
    assert len(kernel(image))==24
    for v in image:
        assert not (add(sq[i] for i in bits(v)) ^ add(ad[i][j] for i,j in combinations(bits(v),2)))
        assert all(mv(tuple(mv(c,v) for c in zip(*ad)),w)==0 for w in image)
    print("nil: all 4060 Jacobi triples, squares, abelian square-zero image of rank 6")
    return ad,pi,u

def semisimple_model():
    m0=induced(0)
    m1=induced(1)
    check_form(m0,g)
    check_form(m1,g)
    f0,r0=extension(m0,g)
    f1,r1=extension(m1,g)
    assert not r0 and not r1
    ad0,ad1=sd(m0,g,f0),sd(m1,g,f1)
    # Jacobi has degree <= 2. Check at 0, 1 and the leading coefficient.
    for ad in (ad0,ad1,[plus(a,b) for a,b in zip(ad0,ad1)]):
        check_table(ad)
    mat=[list(map(lambda x,y:polys(x,x^y),a,b)) for a,b in zip(ad0,ad1)]
    # Packed polynomials: bits are coefficients in F2[A].
    for k in range(14,30):
        r=[[add(mul(c,mat[k][p][j]) for p,c in enumerate(row) if c)
            for j in range(30)] for row in mat[k]]
        x=[0]*14
        for i in range(12):
            h=12 if mat[12][i][i] else 13
            x[i]=r[h][i]
        x[12]=r[1][1]
        x[13]=r[0][0]
        ep=r[14][14]^add(mul(x[t],mat[t][14][14]) for t in range(14))
        for j,l in product(range(30),repeat=2):
            assert r[j][l]==(ep*(l==j>=14))^add(mul(x[t],mat[t][j][l]) for t in range(14))
        assert ep==(2 if k-14 in (6,9) else 0)
        if k-14==6:
            assert x==[0]*12+[1,1]
    for b in (0,1):
        block=[i for i in range(16) if i.bit_count()%2==0 and m0[13][i]==(b<<i)]
        cols=[sum(m0[k][i]<<(16*r) for r,k in enumerate([0,2,6,8])) for i in block]
        assert len(kernel(cols))==(3 if not b else 0)
    assert f0[6][9]==0 and f1[6][9]==(1<<12)
    assert all(m0[12][j]==m1[12][j]==m0[13][j]==0 and m1[13][j]==1<<j for j in (6,9))
    print("semisimple: polynomial Jacobi on all 4060 triples, squares and switch data over F2[A]")
    return ad0,ad1

if __name__=='__main__':
    nil_model()
    semisimple_model()
