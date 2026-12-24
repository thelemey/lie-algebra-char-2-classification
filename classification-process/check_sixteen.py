#!/usr/bin/env python3
"""Note 33. Symbolic identities over F_2[A,B,P,Q], no dependencies."""
from itertools import combinations
if not __debug__:
    raise RuntimeError("Run without -O")

# A polynomial is a set of monomials. Each exponent uses a base-32 digit.
# Degrees in this script are <= 12, including both sides of each identity.
O=frozenset()
I=frozenset([0])
A,B,P,Q=(frozenset([32**i]) for i in range(4))

def mul(*factors):
    out=I
    for t in factors:
        if not t:return O
        if t!=I:out=multiply(out,t)
    return out

def multiply(f,g):
    r=set()
    for i in f:
        for j in g:
            if i+j in r:r.remove(i+j)
            else:r.add(i+j)
    return frozenset(r)

# Basis of sl_3 in the order E12,E21,E23,E32,E13,E31,H1,H2.
units=[(0,1),(1,0),(1,2),(2,1),(0,2),(2,0)]
basis=[{t} for t in units]+[{(0,0),(1,1)},{(1,1),(2,2)}]

def lie_m(i,j):
    r=set()
    for a,b in basis[i]:
        for c,d in basis[j]:
            if b==c:r^={(a,d)}
            if d==a:r^={(c,b)}
    return {u:I for u,pair in enumerate(units+[(0,0),(2,2)]) if pair in r}

def put(vec,k,c):
    v=vec.get(k,O)^c
    if v:vec[k]=v
    else:vec.pop(k,None)

def apply(cols,vec):
    r={}
    for i,x in vec.items():
        for j,y in cols[i].items():put(r,j,mul(x,y))
    return r

def action():
    R=[[{} for _ in range(8)] for _ in range(8)]
    for l in range(8):
        i,j,k=l%2,(l//2)%2,l//4
        def term(a,b,c,d,poly=I):
            if min(b,c,d)<0 or d>1:return
            put(R[a][l], b%2+2*(c%2)+4*d, mul(poly,P if b==2 else I,Q if c==2 else I))
        term(1,i+1,j,k)
        term(3,i,j+1,k)
        term(3,i-1,j,k+1)
        term(5,i,j,k+1)
        term(0,i-1,j,k,A^(I if j!=k else O))
        term(0,i,j+1,k-1)
        term(2,i,j-1,k,B^(I if k else O))
        term(2,i+1,j,k-1)
        if k:term(2,i,j-1,k)
        term(6,i,j,k,A^(I if j!=k else O))
        term(7,i,j,k,B^(I if i!=k else O))
    for l in range(8):
        for a,b in [(0,2),(2,0)]:
            for j,c in apply(R[a],R[b][l]).items():put(R[4][l],j,c)
    return R

def table():
    R=action()
    T=[[{} for _ in range(16)] for _ in range(16)]
    for i in range(8):
        for j in range(8):
            T[i][j]=lie_m(i,j)
            T[i][j+8]=T[j+8][i]={8+k:c for k,c in R[i][j].items()}
            T[i+8][j+8]={a^1:r[j][7-i] for a,r in enumerate(R) if 7-i in r[j]}
    return T

def verify():
    T=table()
    dual=[1,0,3,2,5,4,7,6]+list(range(15,7,-1))
    for i in range(16):
        assert not T[i][i]
        for j in range(16):
            assert T[i][j]==T[j][i]
            for k in range(16):
                assert T[i][j].get(dual[k],O)==T[j][k].get(dual[i],O),(i,j,k,T[i][j],T[j][k])
    for i,j,k in combinations(range(16),3):
        v={}
        for u,w,t in ((i,j,k),(j,k,i),(k,i,j)):
            for idx,c in apply(T[u],T[w][t]).items():put(v,idx,c)
        assert not v,(i,j,k,v)
    # Triples of coefficients of ad(H1), ad(H2), and the odd projector.
    sq=[(O,O,b) for b in [O,P,O,Q,O,O]]
    sq.extend([(I,O,mul(A,A)^A),(O,I,mul(B,B)^B)])
    sq.extend([(O,O,O)]*3)
    sq.extend([(B,O,mul(A^I,B)),(I,I,A^B),
               (P,P,mul(P,A^B^I)),(Q,Q,mul(Q,A^B^I)),
               (mul(P,Q),mul(P,Q),mul(P,Q,A^B))])
    for i,(r,s,t) in enumerate(sq):
        for j in range(16):
            v=apply(T[i],T[i][j])
            for h,c in [(6,r),(7,s)]:
                for k,d in T[h][j].items():put(v,k,mul(c,d))
            if j>=8:put(v,j,t)
            assert not v,(i,j,v)
    print("Dimension 16 over F2[A,B,P,Q]: 560 Jacobi triples, invariant form, 256 squares OK")

if __name__=="__main__":verify()
