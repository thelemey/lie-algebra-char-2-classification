#!/usr/bin/env python3
"""Note 54. Compare two 248-dimensional tables by direct linear algebra over F_32."""
from itertools import combinations, combinations_with_replacement
from functools import reduce
from operator import xor
from math import comb
import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O")


def product(a,b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        b >>= 1
        a <<= 1
        if a & 32:
            a ^= 0b100101  # t^5+t^2+1
    return v


M = [[product(a,b) for b in range(32)] for a in range(32)]
INV = [0]+[row.index(1) for row in M[1:]]
F = np.array(M,dtype=np.uint8)
W = range(1,32)
R = range(8)
# Covectors are the first four Moore rows, with the fifth as extra variable.
EVAL = {}
for a in W:
    e = [a]
    for _ in range(4):
        e.append(M[e[-1]][e[-1]])
    EVAL[a] = e


def add(*polys):
    t = {}
    for p in polys:
        for i,v in p.items():
            t[i] = t.get(i,0)^v
    return {i:v for i,v in t.items() if v}


def wedge(p,q):
    return add(*({i|j:M[x][y]} for i,x in p.items() for j,y in q.items() if not i&j))


def contract(a,p):
    return add(*({i^(1<<j):M[x][z]} for i,x in p.items()
                 for j,z in enumerate(EVAL[a]) if i>>j&1))


def base(a,extra):
    # For weight a, eliminate the first variable using the pivot a != 0.
    vec = [{1<<i:1, 1:M[EVAL[a][i]][INV[a]]} for i in range(1,5)]
    out = [{0:1}]
    for z in vec[:3]:
        out += [wedge(p,z) for p in out]
    if extra:
        out = [wedge(add({0:1},vec[3]),p) if j.bit_count()%2==0 else p
               for j,p in enumerate(out)]
    assert all(not contract(a,p) for p in out)
    return out


def table(extra):
    B = {a:base(a,extra) for a in W}
    T = np.zeros((32,32,8,8,8),dtype=np.uint8)
    for a,b in combinations(W,2):
        c = a^b
        for i,p in enumerate(B[a]):
            for j,q in enumerate(B[b]):
                r = contract(c,wedge(p,q))
                coeff = [r.get(k<<1,0) for k in R]
                assert r == add(*(wedge({0:x},v) for x,v in zip(coeff,B[c]) if x))
                T[a,b,i,j] = T[b,a,j,i] = coeff
    return T


def check_jacobi(T):
    # A row gives all output coefficients of [[x_i,y_j],z_k].
    def block(a,b,c):
        return np.bitwise_xor.reduce(F[T[a,b,:,:,:,None,None],
                                        T[a^b,c,None,None,:,:,:]], axis=2)
    for a,b,c in combinations_with_replacement(W,3):
        if not (a^b^c) or a==c:
            continue
        v = block(a,b,c) ^ block(b,c,a).transpose(2,0,1,3) ^ block(c,a,b).transpose(1,2,0,3)
        assert not v.any(), (a,b,c)
    print(f"Jacobi on {comb(248,3)} triples OK",flush=True)


def scale_row(v):
    # Pack one field element per byte. Repeated multiplication by t.
    mask = int.from_bytes(b'\x10'*(31*64),'little')
    out = [0]
    for _ in range(5):
        out.extend([x^v for x in out])
        carry = v & mask
        v = ((v^carry)<<1) ^ (carry>>4) ^ (carry>>2)
    return out


def derivations(T):
    # Unknown D_a[i,p] multiplies the p-th basis vector of the image of i.
    # Within one output equation each of the three weight blocks is disjoint.
    pivots = {}
    shifts = [512*(a-1) for a in range(32)]
    scalar_shifts = [8*i for i in R]
    for a,b in combinations(W,2):
        c = a^b
        block = T[a,b].tolist()
        for i in R:
            for j in R:
                out = sum(v << (64*p) for p,v in enumerate(block[i][j]))
                for k in R:
                    x = sum(block[p][j][k]<<scalar_shifts[p] for p in R)
                    y = sum(block[i][p][k]<<scalar_shifts[p] for p in R)
                    row = ((x << (shifts[a]+64*i)) ^ (y << (shifts[b]+64*j))
                           ^ (out << (shifts[c]+8*k)))
                    while row:
                        pos = (row.bit_length()-1)//8
                        top = row >> (pos*8)
                        if pos not in pivots:
                            multiples = scale_row(row)
                            pivots[pos] = [multiples[M[INV[top]][s]] for s in range(32)]
                            break
                        row ^= pivots[pos][top]
    return len(pivots)


if __name__ == '__main__':
    for extra in (False,True):
        T = table(extra)
        check_jacobi(T)
        rk = derivations(T)
        nullity = 1984-rk
        print("extra",extra,"rank",rk,"weight-zero derivations",nullity,
              "dim Der",248+nullity,flush=True)
        assert nullity == (16 if extra else 21)
