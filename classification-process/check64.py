#!/usr/bin/env python3
"""Tables in note 29. All linear systems are defined over the prime field."""
import itertools as it
import math
if not __debug__:
    raise RuntimeError("Run without -O")

def bits(n):
    while n:
        low=n&-n
        yield low.bit_length()-1
        n ^= low

def compute(twist):
    # U_i has basis e_0,e_1. T consists of even 6-tuples modulo 111111.
    # The four basis vectors in T are {i,4} for i=0,...,3.
    labels=[None]*4
    indices=set(range(6))
    for i,j in it.combinations(range(6),2):
        for a,b in it.product(range(2),repeat=2):
            labels.append({i:a,j:b})
    def elem(x):
        return 1 << labels.index(x)
    def t(pair):
        u=sum(1<<j for j in pair)
        if u & 32: u ^= 63
        return u & 15
    def bracket(i,j):
        if i>j: return bracket(j,i)
        if j<4: return 0
        y=labels[j]
        if i<4: return (((i in y) ^ (4 in y)) << j)
        x=labels[i]
        common=x.keys() & y.keys()
        if len(common)==2:
            return t(x) if all(x[u]!=y[u] for u in common) else 0
        if common:
            u,=common
            if x[u]==y[u]: return 0
            return elem({v:r for v,r in (x|y).items() if v!=u})
        if twist and all((x|y).values()):
            return elem({v:0 for v in indices-(x.keys()|y.keys())})
        return 0
    n=len(labels)
    table=[[bracket(i,j) for j in range(n)] for i in range(n)]
    def outer(i,y):
        out=0
        for j in bits(y):
            out ^= table[i][j]
        return out
    for i,j,k in it.combinations(range(n),3):
        v=outer(i,table[j][k])^outer(j,table[k][i])^outer(k,table[i][j])
        assert not v, (i,j,k,v)
    for i in range(n):
        for j in range(n):
            assert outer(i,table[i][j])==(table[i][j] if i<4 else 0)
    if twist:
        # Labels 1,...,6 in the note correspond to 0,...,5 here.
        def bracket_vectors(x,y):
            answer=0
            for i in bits(x): answer ^= outer(i,y)
            return answer
        x=elem({0:1,1:1})
        def switch(v):
            return v ^ bracket_vectors(x,v)
        z=switch(elem({4:1,5:1}))
        y1=switch(elem({1:1,3:1}))
        y2=switch(elem({1:0,3:1}))
        p=bracket_vectors(y1,z)
        q=bracket_vectors(y2,z)
        assert p==(elem({0:0,2:0})^elem({1:1,2:0}))
        assert q==elem({0:1,2:0})
        assert p and q and p!=q
        print("Switch at u=1: independent bracket values verified")
    # Full matrix D, D(e_j) = sum_i x[j,i] e_i. Each equation is a bitset.
    piv={}
    for i,j in it.combinations(range(n),2):
        rows=[0]*n
        for h in bits(table[i][j]):
            for k in range(n):
                rows[k] ^= 1<<(h*n+k)
        for h in range(n):
            for k in bits(table[h][j]): rows[k] ^= 1<<(i*n+h)
            for k in bits(table[i][h]): rows[k] ^= 1<<(j*n+h)
        for r in rows:
            while r:
                p=r.bit_length()-1
                if p in piv: r ^= piv[p]
                else:
                    piv[p]=r
                    break
    print("twist",twist,"Jacobi",math.comb(n,3),"squares",n*n,
          "rank",len(piv),"dim Der",n*n-len(piv))
    return n*n-len(piv)

if __name__=="__main__":
    dimensions=compute(0),compute(1)
    assert dimensions==(78,71)
