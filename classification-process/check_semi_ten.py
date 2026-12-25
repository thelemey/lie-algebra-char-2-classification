"""Verify the linear and incidence calculations in Note 196, using GF(2^31).

This checks one simultaneous choice of the 21 binary labels, not any
isomorphism test on the full auxiliary Lie algebra.
"""
from itertools import combinations
from functools import reduce
from operator import xor

if not __debug__:
    raise RuntimeError("Run without -O")


def mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x >> 31:
            x ^= (1 << 31) | 9
    return z


def sq(x):
    return mul(x,x)


def sqrt(x):
    for _ in range(30):
        x = sq(x)
    return x


def inv(x):
    assert x
    y = x
    for _ in range(29):
        y = mul(sq(y),x)
    y = sq(y)
    assert mul(y,x) == 1
    return y


def lam(x):
    return x ^ sqrt(x)


def rank(rows):
    pivots = {}
    for row in rows:
        v = list(row)
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in pivots:
                c = inv(v[j])
                pivots[j] = [mul(c,a) for a in v]
                break
            v = [a ^ mul(v[j],b) for a,b in zip(v,pivots[j])]
    return len(pivots)


def sum_vec(*vs):
    return tuple(reduce(xor,col) for col in zip(*vs))


def scale(a,v):
    return tuple(mul(a,b) for b in v)


def wedge(x,y):
    return tuple(mul(x[i],y[j]) ^ mul(x[j],y[i])
                 for i,j in combinations(range(len(x)),2))


def dot(v,w):
    return reduce(xor,(mul(a,b) for a,b in zip(v,w)))


def ten(values):
    A = values[0]
    a = (lam(A),0,0,0,0,0)
    rows = [a]
    conditions = []
    E = [tuple(int(i==j) for j in range(4)) for i in range(4)]
    pairs = [(E[i],E[j]) for i in (0,1) for j in (2,3)]
    pairs.append((sum_vec(E[0],E[2]),sum_vec(E[1],E[3])))
    eta = tuple(int(j==i+1 and not i%2) for i,j in combinations(range(6),2))
    for k in range(10):
        B,C = values[1+2*k:3+2*k]
        if k<5:
            u,v = pairs[k]
        else:
            i = (k-5)%4
            P = lam(C)^mul(lam(A),mul(C,inv(A)))
            assert P
            u,v = scale(P,E[i^1]),E[i]
        b = (lam(B),int(k>=5),*u)
        c = (lam(C),0,*v)
        assert rank([a,b,c]) == 3
        ab,ac,bc = wedge(a,b),wedge(a,c),wedge(b,c)
        if k<5:
            conditions.extend([ab,ac,bc])
        else:
            assert dot(ab,eta)
            conditions.append(sum_vec(scale(A,bc),scale(B,ac),scale(C,ab)))
        rows.extend([b,c])
    assert rank(rows) == 6 and rank([r[:1]+r[2:] for r in rows]) == 5
    assert all(dot(f,eta) == 0 for f in conditions)
    assert rank(conditions[:15]) == 9
    assert rank(conditions) == 14
    return len(conditions),rank(conditions)


if __name__ == "__main__":
    # x^31 + x^3 + 1 divides X^(2^31)-X and has no binary roots.
    # Since 31 is prime, all irreducible factors have degree 31.
    assert sq(sqrt(2)) == 2
    vals = [1<<i for i in range(1,22)]
    for j in range(21):
        n,r = ten(vals[j:]+vals[:j])
    print("21 simultaneous assignments. Conditions:",n,"rank:",r,"nullity:",15-r)
