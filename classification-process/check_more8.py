"""Polynomial check for note 222, using 20 formal variables.
Bits [0,5), [5,10), [10,15), [15,20) encode lambda, mu, nu, rho.
"""
from functools import lru_cache
from itertools import product
from check_triples8 import triple


@lru_cache(None)
def extended(x, a, y, b, z, c):
    if a >= 4 > b:
        return extended(y, b, x, a, z, c)
    out = [0] * 8
    for u, f in triple(x, a, y, b, z, c):
        out[u] ^= f
    if a >= 4 or (b >= 4 and c >= 4):
        return tuple((u, f) for u, f in enumerate(out) if f)
    i, j, k = a % 4, b % 4, c % 4
    block = 4 if b >= 4 else c - k

    def phi(r, s, f):
        if k ^ r == 1:
            out[s + block] ^= f
        if k ^ s == 1:
            out[r + block] ^= f

    for w, offset in [(0, 10), (2, 15)]:
        f = (x ^ y) << offset
        if i == w ^ 1:
            phi(w, j, f)
        if j == w ^ 1:
            phi(i, w, f)
        if i ^ j == 1 and k == w ^ 1:
            out[w + block] ^= f
        if i == w ^ 1 and j == w ^ 1:
            out[k + block] ^= f
    return tuple((u, f) for u, f in enumerate(out) if f)


@lru_cache(None)
def multiply(x, y):
    result = 0
    for i in range(20):
        if x >> i & 1:
            for j in range(20):
                if y >> j & 1:
                    result ^= 1 << (20 * min(i, j) + max(i, j))
    return result


def verify():
    letters = range(8)
    for a, b, c in product(letters, repeat=3):
        assert not extended(1, a, 1, a, 4, c)
        expected = {1: 3 << 10, 3: 3 << 15}.get(a, 0)
        assert extended(1, a, 2, b, 1, a) == (((b, expected),) if expected else ())
        value = extended(1, a, 2, b, 4, c)
        assert value == extended(2, b, 1, a, 4, c)
        total = [0] * 8
        for term in (value, extended(2, b, 4, c, 1, a), extended(4, c, 1, a, 2, b)):
            for u, f in term:
                total[u] ^= f
        assert not any(total), (a, b, c, total)
    print("512 triples: alternating bracket, symmetry, cyclic identity, new basis squares")
    for a, b, c, d, e in product(letters, repeat=5):
        total = [0] * 8
        for u, f in extended(4, c, 8, d, 16, e):
            for v, g in extended(1, a, 2, b, 28, u):
                total[v] ^= multiply(f, g)
        for u, f in extended(1, a, 2, b, 4, c):
            for v, g in extended(7, u, 8, d, 16, e):
                total[v] ^= multiply(f, g)
        for u, f in extended(1, a, 2, b, 8, d):
            for v, g in extended(4, c, 11, u, 16, e):
                total[v] ^= multiply(f, g)
        for u, f in extended(1, a, 2, b, 16, e):
            for v, g in extended(4, c, 8, d, 19, u):
                total[v] ^= multiply(f, g)
        assert not any(total), (a, b, c, d, e, total)
    print("32768 quintuples: derivation identity in 20 formal variables")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    verify()
