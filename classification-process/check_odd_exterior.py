#!/usr/bin/env python3
"""Binary checks of the odd exterior model in note 82, n = m = 3, 4, 5."""
from functools import lru_cache, reduce
from itertools import combinations
from operator import xor


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


@lru_cache(None)
def mul(p, q):
    # The bit at position S represents the monomial on the subset S.
    return reduce(xor, (1 << (a | b) for a in bits(p) for b in bits(q) if not a & b), 0)


@lru_cache(None)
def contract(i, p):
    return reduce(xor, (1 << (a ^ (1 << b)) for a in bits(p) for b in bits(i & a)), 0)


def poisson(i, p, j, q):
    return mul(contract(j, p), q) ^ mul(p, contract(i, q))


def rank(vectors):
    row = {}
    for x in vectors:
        while x and x.bit_length() in row:
            x ^= row[x.bit_length()]
        if x:
            row[x.bit_length()] = x
    return len(row)


def check(n):
    v = range(1 << n)
    odd = [s for s in v if s.bit_count() % 2]
    singletons = sum(1 << (1 << b) for b in range(n))
    sectors = [[s for s in odd if i or s.bit_count() < n] for i in v]
    basis = [(i, s) for i in v for s in sectors[i]]
    index = {x: j for j, x in enumerate(basis)}
    dim = len(basis)
    assert dim == (1 << (2*n - 1)) - n % 2
    table = [[0] * dim for _ in basis]
    for a, (i, s) in enumerate(basis):
        u = 1 << s
        p = u ^ contract(i, u)
        for b, (j, t) in enumerate(basis):
            q = (1 << t) ^ contract(j, 1 << t)
            out = poisson(i, p, j, q)
            oddpart = sum(1 << h for h in sectors[i ^ j] if out >> h & 1)
            assert out == oddpart ^ contract(i ^ j, oddpart)
            table[a][b] = sum(1 << index[i ^ j, h] for h in bits(oddpart))
            if a >= b:
                assert table[a][b] == table[b][a]
            if a == b:
                assert table[a][b] == 0

        # Independently check (3) on the full commutative algebra A.
        linear = u & singletons
        h = mul(u, contract(i, u))
        for j in v:
            multiplier = contract(j, linear) ^ contract(j, h)
            for t in v:
                first = poisson(i, p, j, 1 << t)
                assert poisson(i, p, i ^ j, first) == mul(multiplier, 1 << t)

    # Every unequal pair covers its sector. Same-sector brackets span H.
    assert rank(table[a][b] for a, (i, _) in enumerate(basis)
                for b, (j, _) in enumerate(basis) if i == j) == len(sectors[0])
    for i, j in combinations(v[1:], 2):
        assert rank(table[index[i, s]][index[j, t]]
                    for s in odd for t in odd) == len(odd)

    # The projection of [X_i,X_i] onto the linear part paired with j.
    for i in v[1:]:
        for j in v[1:]:
            functional = sum(1 << index[0, 1 << b] for b in bits(j))
            rows = [sum(((table[index[i, s]][index[i, t]] & functional).bit_count() % 2) << k
                        for k, t in enumerate(odd)) for s in odd]
            assert rank(rows) == (0 if i == j else 2)

    def act(a, vector):
        return reduce(xor, (table[a][b] for b in bits(vector)), 0)

    count = 0
    for a, b, c in combinations(range(dim), 3):
        ab, bc, ca = table[a][b], table[b][c], table[c][a]
        value = (act(a, bc) if bc else 0) ^ (act(b, ca) if ca else 0) ^ (act(c, ab) if ab else 0)
        assert not value, (n, a, b, c)
        count += 1
    print(f"n=m={n} dim={dim} H={len(sectors[0])} Jacobi={count} squares={dim*len(v)**2}",
          flush=True)


if __name__ == "__main__":
    for n in (3, 4, 5):
        check(n)
