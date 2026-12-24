#!/usr/bin/env python3
"""Notes 45–46. Exact computations in the exterior algebra over F_2."""
import json
from functools import cache
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O")


def bits(x):
    while x:
        p = x & -x
        yield p.bit_length()-1
        x ^= p


def xor(seq):
    s = 0
    for v in seq:
        s ^= v
    return s


# Polynomials are bit sets of monomials, monomials are bit sets of variables.
@cache
def mul(x, y):
    return xor(1 << (p | q) for p in bits(x) for q in bits(y) if not p & q)


@cache
def contract(a, x):
    return xor(1 << (p ^ (1 << j)) for p in bits(x) for j in bits(p & a))


def vector(a):
    return xor(1 << (1 << j) for j in bits(a))


def basis(n, a):
    pivot = a & -a
    vec = [vector(b ^ (pivot if b & a else 0)) for b in (1 << i for i in range(n)) if b != pivot]
    out = [1]
    for v in vec:
        out += [mul(v, p) for p in out]
    return out


def table(n, block):
    size = 1 << (n-1)
    weights = range(1, 1 << n)
    pairs = [(a, p) for a in weights for p in block(n, a)]
    pos = {}
    for a in weights:
        B = block(n, a)
        for mask in range(1 << size):
            p = xor(B[i] for i in bits(mask))
            assert not contract(a, p) and (a, p) not in pos
            pos[a, p] = mask << (size*(a-1))
    T = []
    for a, p in pairs:
        row = []
        for b, q in pairs:
            t = mul(contract(b, p), q) ^ mul(p, contract(a, q))
            assert t == contract(a ^ b, mul(p, q))
            row.append(pos[a ^ b, t] if a != b else 0)
        T.append(row)
    return T, pairs, pos


def old_basis(n, a):
    # The coordinates of check_twenty_eight.py, independent of its code.
    assert n == 3
    if a < 4:
        x, y = ((a & 1) << 1) | (a >> 1), 4
    else:
        x, y = 1 ^ ((a & 1) << 2), 2 ^ ((a & 2) << 1)
    x, y = vector(x), vector(y)
    return [x, 1, mul(x, y), y]


def compare28():
    data = json.loads(Path(__file__).with_name("tables28.json").read_text())
    T, _, _ = table(3, old_basis)
    assert data["envelope31"] == [[i, j, list(bits(T[i][j]))]
                                  for i, j in combinations(range(28), 2) if T[i][j]]
    print("28: all exterior brackets agree with envelope31")


def bracket(T, x, y):
    return xor(T[i][j] for i in bits(x) for j in bits(y))


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def export(T):
    # Entry (i,j) is the eight-bit coordinate mask within weight (i//8+1) XOR (j//8+1).
    rows = []
    for i, row in enumerate(T):
        r = []
        for j in range(i+1, 120):
            a = (i//8+1) ^ (j//8+1)
            offset = 8*max(0, a-1)
            v = row[j] >> offset
            assert v < 256 and row[j] == v << offset and (a or v == 0)
            r.append(v)
        rows.append(r)
    return dict(field="F2", dimension=120, index_base=0, block_size=8,
                weight_order=list(range(1, 16)), upper_triangle=rows)


def check(T, pairs, pos):
    n = len(T)
    assert n == 120
    for i, (a, p) in enumerate(pairs):
        assert T[i][i] == 0
        for j, (b, q) in enumerate(pairs):
            assert T[i][j] == T[j][i]
            assert xor(T[i][l] for l in bits(T[i][j])) == ((contract(b, p) & 1) << j)
    count = 0
    for i, j, k in combinations(range(n), 3):
        value = 0
        for x, y, z in ((i,j,k), (j,k,i), (k,i,j)):
            for l in bits(T[x][y]):
                value ^= T[l][z]
        assert value == 0, (i,j,k)
        count += 1
    print(f"120: {count} Jacobi triples and {n*n} square actions OK")
    points = range(1,16)
    planes = {tuple(sorted([a,b,a^b])) for a,b in combinations(points,2)}
    assert len(planes) == 35
    for a,b,c in planes:
        for i,j in ((a,b),(b,c),(c,a)):
            assert rank(T[x][y] for x in range(8*i-8,8*i)
                        for y in range(8*j-8,8*j)) == 8
    # Compute F and K by intersections of the actual restriction kernels.
    F, K = {}, {}
    for a in points:
        polys = [p for i,p in pos if i == a]
        perp = [h for h in points if (a & h).bit_count()%2 == 0]
        ideals = {h:{mul(vector(h),p) for p in polys} for h in perp}
        assert all(len(s) == 16 for s in ideals.values())
        f = set.intersection(*ideals.values())
        assert len(f) == 2
        F[a] = pos[a, max(f)]
        G = []
        for D in planes:
            if a not in D:
                continue
            keys = [h for h in perp if all((h & j).bit_count()%2 == 0 for j in D)]
            s = set.intersection(*(ideals[h] for h in keys))
            assert len(keys) == 3 and len(s) == 4
            assert all(ideals[h] & ideals[l] == s for h,l in combinations(keys,2))
            K[a,D] = [pos[a,p] for p in s if p]
            G.extend(K[a,D])
        assert rank(G) == 4
        assert rank(pos[a,p] for s in ideals.values() for p in s) == 7
    nonzero = 0
    for (a,D),(b,E) in combinations(K,2):
        image = {bracket(T,x,y) for x in K[a,D] for y in K[b,E]}
        if set(D).isdisjoint(E):
            assert image == {0, F[a^b]}
            nonzero += 1
        else:
            assert image == {0}
    print(f"120: 35 planes, {len(K)} flags, {len(K)*(len(K)-1)//2} pairs, {nonzero} nonzero")


if __name__ == "__main__":
    compare28()
    T, pairs, pos = table(4, basis)
    check(T, pairs, pos)
    assert export(T) == json.loads(Path(__file__).with_name("table120.json").read_text())
    print("120: table120.json verified")

