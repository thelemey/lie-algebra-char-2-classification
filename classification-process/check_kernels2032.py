#!/usr/bin/env python3
"""Notes 56–57. A nontrivial codimension-two example over F_128."""
from collections import Counter
from functools import cache
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O")


def product(a,b):
    v = 0
    while b:
        if b&1:
            v ^= a
        b >>= 1
        a <<= 1
        if a & 128:
            a ^= 0b10000011  # t^7+t+1
    return v


M = [[product(a,b) for b in range(128)] for a in range(128)]
INV = [0]+[row.index(1) for row in M[1:]]
POINTS = range(1,128)
U = (1,2,4,8,16,32,64)
Q,R = 32,64
# Coordinates in the seven Moore rows. The last two variables are q,r.
G = {0:1,7:1,Q|7:1}
C = ({1:1, Q|1:1, Q|2:1, 3:1, R|28:1}, {28:1})
EVAL = {}
for i in POINTS:
    values = [i]
    for _ in range(6):
        values.append(M[values[-1]][values[-1]])
    EVAL[i] = dict(zip(U,values))


def accumulate(t, j, v):
    if not v:
        return
    x = t.get(j,0)^v
    if x:
        t[j] = x
    else:
        t.pop(j)


def add(*args):
    out = {}
    for arg in args:
        for i,v in arg.items():
            accumulate(out,i,v)
    return out


def wedge(p,q):
    out = {}
    for i,x in p.items():
        for j,y in q.items():
            if not (i&j):
                accumulate(out,i^j,M[x][y])
    return out


def contract(a,p):
    out = {}
    for i,v in p.items():
        for j,z in a.items():
            if i&j:
                accumulate(out,i^j,M[v][z])
    return out


def parity(p,odd):
    return {i:v for i,v in p.items() if i.bit_count()%2==odd}


def verify_parameters():
    for w in ({Q:1},{R:1},{Q:1,R:1}):
        c = add(*(C[j] for j,t in enumerate((Q,R)) if t in w))
        def partial(p):
            return add(contract(w,p),parity(p,1) if Q in w else {})
        assert not partial(G)
        # alpha is z_1 when w has a q component. Its Frobenius square is z_2.
        assert not add(partial(c),{2:1} if Q in w else {})


@cache
def multiplier(i,j):
    return contract(EVAL[i],C[j])


def action(i,j,p):
    return add(contract(({Q:1},{R:1})[j],p),
               parity(p,0) if j==0 else {},wedge(multiplier(i,j),p))


def in_kernel(i,p):
    return (not contract(EVAL[i],p) and not action(i,0,p) and not action(i,1,p))


def kernel(i):
    # Solve all three equations by column elimination on the full exterior algebra.
    pivots = {}
    result = []
    for a in sorted(range(128),key=int.bit_count,reverse=True):
        v = {a:1}
        maps = (contract(EVAL[i],v),action(i,0,v),action(i,1,v))
        col = {128*j+t:x for j,A in enumerate(maps) for t,x in A.items()}
        while col:
            k = min(col)
            if k not in pivots:
                inv = INV[col[k]]
                pivots[k] = ({u:M[inv][s] for u,s in col.items()},
                             {u:M[inv][s] for u,s in v.items()})
                break
            c = col[k]
            B,P = pivots[k]
            for t,x in B.items():
                accumulate(col,t,M[c][x])
            for t,x in P.items():
                accumulate(v,t,M[c][x])
        else:
            assert in_kernel(i,v)
            result.append(v)
    # Columns processed in descending degree give a filtration-adapted kernel basis.
    assert Counter(min(t.bit_count() for t in p) for p in result)=={0:1,1:4,2:6,3:4,4:1}
    return result


def bracket(i,p,j,q):
    return contract(EVAL[i^j],wedge(G,wedge(p,q))) if i!=j else {}


def main():
    verify_parameters()
    B = {i:kernel(i) for i in POINTS}
    print("2032: all 127 kernels with layers 1,4,6,4,1 OK",flush=True)
    for i,j in ((1,2),(3,17),(42,99)):
        for p in B[i]:
            for q in B[j]:
                assert in_kernel(i^j,bracket(i,p,j,q))
    rng = Random(56057)
    for _ in range(600):
        i,j,k = rng.sample(POINTS,3)
        p,q,r = (rng.choice(B[h]) for h in (i,j,k))
        jacobi = {}
        for _ in range(3):
            b = bracket(i,p,j,q)
            assert in_kernel(i^j,b)
            jacobi = add(jacobi,bracket(i^j,b,k,r))
            i,j,k,p,q,r = j,k,i,q,r,p
        assert not jacobi
    print("2032: three full bracket blocks and 600 sampled Jacobi triples OK")


if __name__=="__main__":
    main()
