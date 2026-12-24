#!/usr/bin/env python3
"""Note 59 over F2: build the determinant model without using the local tables."""
from itertools import combinations
from functools import cache
from check_exterior import bits, xor, rank, mul, vector

if not __debug__:
    raise RuntimeError("Run without -O")

points = range(1,32)


def dot(x,y):
    return (x & y).bit_count() & 1


@cache
def volume(i,p,j,q):
    f = mul(mul(vector(i),vector(p)),mul(vector(j),vector(q)))
    return xor(31^s for s in bits(f))


def construct():
    bases = []
    pos = {}
    for i in points:
        r = i & -i
        unit = [1<<j for j in range(5) if 1<<j != r]
        basis = [(a ^ (r if a&i else 0),0) for a in unit]+[(0,a) for a in unit]
        bases += [(i,x,p) for x,p in basis]
        for mask in range(256):
            x = xor(basis[v][0] for v in bits(mask))
            p = xor(basis[v][1] for v in bits(mask))
            assert (i,x,p) not in pos and not dot(i,x)
            pos[i,x,p] = pos[i,x,p^i] = mask << (8*(i-1))
    T = []
    for i,x,p in bases:
        row = []
        for j,y,q in bases:
            if i==j:
                row.append(0)
                continue
            z = dot(x,j)*y ^ dot(y,i)*x ^ volume(i,p,j,q)
            t = dot(x,j)*q ^ dot(x,q)*i ^ dot(y,i)*p ^ dot(y,p)*j
            row.append(pos[i^j,z,t])
        T.append(row)
    return bases,T


def check():
    basis,T = construct()
    assert len(basis) == 248
    squares = []
    for a,(i,x,p) in enumerate(basis):
        assert T[a][a]==0
        diag = 0
        for b,(j,y,q) in enumerate(basis):
            assert T[a][b] == T[b][a]
            assert xor(T[a][k] for k in bits(T[a][b])) == dot(x,j)<<b
            diag |= dot(x,j)<<b
        squares.append(diag)
    assert rank(squares)==5
    support = [[tuple(bits(v)) for v in row] for row in T]
    count = 0
    for i,j,k in combinations(range(248),3):
        value = 0
        for t in support[i][j]:
            value ^= T[t][k]
        for t in support[j][k]:
            value ^= T[t][i]
        for t in support[k][i]:
            value ^= T[t][j]
        assert not value, (i,j,k)
        count += 1
    print("determinant 248:",count,"Jacobi triples and 61504 square actions OK")
    # Recover the sum of the ideals from their intrinsic defining condition in 38.
    flags = 0
    for i in points:
        for j in points:
            if j>=i^j or i==j:
                continue
            vectors = []
            for p in points:
                if p in (i,j,i^j):
                    continue
                # Linear equations ell_(i+j,p)([x_i,y_j])=0 for all y_j.
                cov = sum(dot(basis[b][1],p)<<b for b in range(8*(i^j)-8,8*(i^j)))
                rows = [sum(((T[8*i-8+a][8*j-8+b]&cov).bit_count()%2)<<a
                            for a in range(8)) for b in range(8)]
                kernel = [x for x in range(256) if all(not dot(r,x) for r in rows)]
                assert len(kernel)==16
                vectors.extend(kernel)
            assert rank(vectors)==7
            flags += 1
    assert flags==465
    print("determinant 248:",flags,"flags, sum of kernels has dimension 7")


if __name__=="__main__":
    check()
