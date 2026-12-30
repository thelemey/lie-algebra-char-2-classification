"""Finite certificate for note 253. Run with Python 3, no -O.
Uses model59.py, graded59.py and correction59.txt in this directory.
All scalars and all elimination are over F8. Vectors are sparse dictionaries.
"""
from functools import reduce
from itertools import combinations
from operator import xor
from model59 import (mul, inv, weight, addto, Rows, rank, build, verify,
                     bracket, evaluate, scalar)

steps = [
    (1, '60120404', '026'), (2, '44010747', '600'), (3, '22003322', '440'),
    (4, '02661731', '000'), (5, '60130603', '000'), (6, '33607776', '422'),
    (7, '15062762', '606'), (1, '40551654', '060'), (2, '01003307', '004'),
    (3, '53031561', '442'), (4, '21476245', '620'), (5, '15011610', '646'),
    (6, '22047211', '422')]

def kernel(rows, names):
    # Rows uses the last nonzero column as pivot. Solve from low to high.
    for i in names:
        if i not in rows.pivots:
            v = {i: 1}
            for j, r in sorted(rows.pivots.items()):
                c = reduce(xor, (mul[a][v.get(h, 0)] for h, a in r.items()), 0)
                if c:
                    v[j] = c
            yield v

def combine(v, basis):
    out = {}
    for i, c in v.items():
        addto(out, basis[i], c)
    return out

def cocycles(tab):
    pairs = [(i,j) for i,j in combinations(range(59),2) if weight[i]==weight[j]]
    index = {x:i for i,x in enumerate(pairs)}
    piv = Rows()
    for i,j,k in combinations(range(59),3):
        if weight[i]^weight[j]^weight[k]:
            continue
        row = {}
        for a,b,c in [(i,j,k),(j,k,i),(k,i,j)]:
            for d,e in tab.ad[a][b].items():
                if d!=c:
                    addto(row,{index[tuple(sorted((d,c)))]:e})
        piv.insert(row)
    assert (len(pairs),len(piv)) == (199,176)
    return [{pairs[j]:c for j,c in v.items()} for v in kernel(piv,range(len(pairs)))]

def inverse(M):
    n = len(M)
    X = [list(v)+[int(i==j) for j in range(n)] for i,v in enumerate(M)]
    for i in range(n):
        k = next(k for k in range(i,n) if X[k][i])
        X[i],X[k] = X[k],X[i]
        X[i] = [mul[inv[X[i][i]]][u] for u in X[i]]
        for k in range(n):
            if k!=i:
                X[k] = [y^mul[x][X[k][i]] for x,y in zip(X[i],X[k])]
    return [v[n:] for v in X]

def mm(X,Y):
    return [[reduce(xor,(mul[u][v] for u,v in zip(row,col)),0)
             for col in zip(*Y)] for row in X]

def plus(X,Y):
    return [[x^y for x,y in zip(r,s)] for r,s in zip(X,Y)]

def comm(X,Y):
    return plus(mm(X,Y),mm(Y,X))

def coords(tor):
    piv = Rows()
    for i,v in enumerate(tor):
        r = {-1-i:1}
        addto(r,v)
        assert piv.insert(r)
    def get(x):
        r = x.copy()
        for i in sorted(piv.pivots,reverse=True):
            if i in r:
                addto(r,piv.pivots[i],r[i])
        assert all(j<0 for j in r)
        return {-1-j:v for j,v in r.items()}
    return get

def change(tab,tor,images,index,vector,c):
    x = combine(dict(enumerate(map(int,vector))),images[index])
    c = dict(enumerate(map(int,c)))
    w = x.copy()
    addto(w,combine(c,tor))
    nt = [v.copy() for v in tor]
    for i,v in enumerate(nt):
        if index>>i&1:
            addto(v,w)
    new = {}
    for a,vecs in images.items():
        new[a] = []
        for v in vecs:
            y = bracket(tab,x,v)
            addto(y,v,1^evaluate(a,c))
            new[a].append(y)
    return nt,new

def family(tab):
    tor = [{i:1} for i in range(3)]
    img = {a:[{i:1} for i in range(3,59) if weight[i]==a] for a in range(1,8)}
    assert img[4][:2] == [{27:1},{28:1}]
    for step in [(4,'12000000','040')]+steps:
        tor,img = change(tab,tor,img,*step)
        yield tor,img

def check(tab,tor,img):
    assert rank(tor+[v for vs in img.values() for v in vs]) == 59
    for i,t in enumerate(tor):
        for s in tor:
            assert not bracket(tab,t,s)
        for a,vs in img.items():
            for v in vs:
                assert bracket(tab,t,v)==(v if a>>i&1 else {})
    get = coords(tor)
    for a,vs in img.items():
        inner = [[get(bracket(tab,v,w)) for w in vs] for v in vs]
        assert rank(c for row in inner for c in row) == 2
        mats = [[[evaluate(j,c) for c in row] for row in inner]
                for j in range(1,8) if a!=j]
        assert all(rank(dict(enumerate(row)) for row in M)==8 for M in mats)
        B = mats[0]
        C = next(C for C in mats if C!=B)
        Bi = inverse(B)
        D = mm(Bi,C)
        assert mm(B,Bi)==[[int(i==j) for j in range(8)] for i in range(8)]
        assert any(D[i][j] for i,j in combinations(range(8),2)) or any(
            D[i][j] for j,i in combinations(range(8),2))
        yield vs,Bi,D

def matrix(z,vs):
    def at(x,y):
        return reduce(xor,(mul[val][mul[x.get(i,0)][y.get(j,0)]^
                                   mul[x.get(j,0)][y.get(i,0)]]
                           for (i,j),val in z.items()),0)
    return [[at(v,w) for w in vs] for v in vs]

def equations(piv,values,mod_scalar=False):
    for i in range(8):
        for j in range(8):
            piv.insert({h:c[i][j]^(c[0][0] if mod_scalar and i==j else 0)
                        for h,c in values.items()})

def linear(tab,Z,data):
    piv = Rows()
    ranks = []
    for group in data[:6]:
        for vs,Bi,D in group:
            equations(piv,{h:comm(mm(Bi,matrix(z,vs)),D) for h,z in enumerate(Z)})
        ranks.append(len(piv))
    print('linear ranks',ranks)
    assert ranks==list(range(7,13))
    rem = [combine(v,Z) for v in kernel(piv,range(len(Z)))]
    cob = [{(i,j):tab.ad[i][j].get(c,0) for i,j in combinations(range(59),2)}
           for c in range(3)]
    assert rank(cob)==3 and rank(rem+cob)==len(rem)==11
    rows = Rows()
    for c in cob:
        rows.insert(c)
    return [z for z in rem if rows.insert(z)]

def exterior(bas,data):
    assert len(bas)==8
    piv,sq = Rows(),Rows()
    ranks = []
    for group in data:
        for vs,Bi,D in group:
            A = [mm(Bi,matrix(z,vs)) for z in bas]
            assert all(not any(map(any,comm(X,D))) for X in A)
            co = {(i,j):comm(A[i],A[j]) for i,j in combinations(range(8),2)}
            equations(piv,co)
            co.update({(i,i):mm(X,X) for i,X in enumerate(A)})
            equations(sq,co,True)
        ranks.append(len(piv))
    print('exterior ranks',ranks)
    assert ranks==list(range(4,27,2))+[27,27]
    w, = kernel(piv,combinations(range(8),2))
    r = rank({j:w.get(tuple(sorted((i,j))),0) for j in range(8)} for i in range(8))
    print('kernel generator',w,'rank',r)
    assert r==8
    q, = sq.pivots.values()
    print('quadratic equation',q)
    assert all(i!=j for i,j in q)
    assert rank({j:q.get(tuple(sorted((i,j))),0) for j in range(8)} for i in range(8))==8

def certificate():
    tab = build()
    verify(tab)
    Z = cocycles(tab)
    data = [list(check(tab,*t)) for t in family(tab)]
    print(len(Z),'weight-zero cocycles,',len(data),'checked tori')
    bas = linear(tab,Z,data)
    exterior(bas,data)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    certificate()
