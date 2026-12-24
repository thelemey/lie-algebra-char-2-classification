#!/usr/bin/env python3
"""Note 48. Check unmarked isomorphisms in the ambient algebra over F4."""
from itertools import combinations
from check_exterior import basis, bits, contract, mul, rank, table, xor

if not __debug__:
    raise RuntimeError("Run without -O")

# 2 denotes w and 3 denotes 1+w, where w^2=w+1.
MUL = [[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
ONE = {0:1}
TOP = {15:1}
GEN = [1,2,4,8]


def add(*args):
    out = {}
    for arg in args:
        for i,s in arg.items():
            out[i] = out.get(i,0)^s
    return {i:s for i,s in out.items() if s}


def prod(A,B):
    out = {}
    for i,x in A.items():
        for j,y in B.items():
            if not (i & j & 15):
                out[i^j] = out.get(i^j,0)^MUL[x][y]
    return {i:s for i,s in out.items() if s}


def delta(A):
    return add(*({p^b:x} for p,x in A.items() for b in GEN if p & b and (p>>4) & b))


def poisson(A,B):
    return add(delta(prod(A,B)),prod(A,delta(B)),prod(delta(A),B))


def exterior(a,p):
    return {16*a+i:1 for i in bits(p)}


def theta(h,lam):
    return add(ONE, {15:lam}, *({15^j:r} for j,r in zip(GEN,h)))


def transform(variables, weights):
    images = []
    for p in range(256):
        y = weights[p>>4]
        for j in bits(p&15):
            y = prod(y, variables[j])
        images.append(y)
    return lambda x: add(*(prod({0:s},images[p]) for p,s in x.items()))


def correction(x,r):
    f = {31:r}
    return add(x,delta(prod(f,x)),prod(f,delta(x)))


def rank4(rows):
    pivots = {}
    for v in rows:
        while v:
            p = max(v)
            if p not in pivots:
                inv = [None,1,3,2][v[p]]
                pivots[p] = prod({0:inv},v)
                break
            v = add(v,prod({0:v[p]},pivots[p]))
    return len(pivots)


def verify_change(pairs,G,H,F):
    base = [exterior(a,p) for a,p in pairs]
    new = [F(x) for x in base]
    assert rank4(new) == 120
    assert all(not delta(x) and all(j>=16 for j in x) for x in new)
    for i,j in combinations(range(120),2):
        u = delta(prod(G,prod(base[i],base[j])))
        v = delta(prod(H,prod(new[i],new[j])))
        assert F(u) == v, (i,j)


def verify_models(pairs,pos):
    for g,expected in [(1,4),(1^(1<<14),7),(1^(1<<15),8)]:
        T = []
        for a,p in pairs:
            row = []
            for b,q in pairs:
                r = contract(a^b,mul(g,mul(p,q)))
                row.append(pos[a^b,r] if a!=b else 0)
            T.append(row)
        for i,j,k in combinations(range(120),3):
            assert not xor(T[t][c] for a,b,c in ((i,j,k),(j,k,i),(k,i,j)) for t in bits(T[a][b]))
        squares = []
        for i,(a,p) in enumerate(pairs):
            col = [xor(T[i][t] for t in bits(T[i][j])) for j in range(120)]
            for j,(b,q) in enumerate(pairs):
                diag = (contract(b,p)&1) << j
                nil = pos[b,mul(contract(b,contract(a,g)),q)] if p&1 else 0
                assert col[j] == diag^nil
            squares.append(sum(x << (120*j) for j,x in enumerate(col)))
        assert rank(squares)==expected
        print("120: Jacobi and all squares verified, envelope dimension",120+expected)


def main():
    _,pairs,pos = table(4,basis)
    verify_models(pairs,pos)
    # a=1, shift first exterior variable by w(1+e_a).
    weights = [{16*b:1} for b in range(16)]
    variables = [add({1:1},{0:2,16:2}),{2:1},{4:1},{8:1}]
    S = transform(variables,weights)
    verify_change(pairs,theta([0]*4,1),theta([2,0,0,0],1),
                  lambda x:correction(S(x),2))
    print("120: translation and correction over F4, 7140 brackets OK")
    # a=1, s=w z_2, y=s^2+s=z_2, h is the second coordinate vector.
    weights = [add({16*b:1},{16*b:2,16*(b^1):2}) if b&2 else {16*b:1} for b in range(16)]
    variables = [{1:1,2:3,18:1},{2:1},{4:1},{8:1}]
    S = transform(variables,weights)
    for lam in (0,1):
        verify_change(pairs,theta([0,1,0,0],lam),theta([3,1,0,0],lam),
                      lambda x:correction(S(x),1))
    print("120: two transvections with correction over F4, 14280 brackets OK")


if __name__ == "__main__":
    main()
