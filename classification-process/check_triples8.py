"""Polynomial identities in note 218. Standard library, Python >= 3.9.

A letter 0..3 belongs to V, 4..7 to M. A label is a binary mask
of the five formal arguments. A linear coefficient uses bits 0..4
for lambda and 5..9 for mu. Unordered products have their own bits.
"""
from functools import lru_cache
from itertools import product


@lru_cache(None)
def triple(x, a, y, b, z, c):
    if a >= 4 > b:
        return triple(y, b, x, a, z, c)
    i, j, k = a % 4, b % 4, c % 4
    h = x ^ y
    p = (i ^ j == 1)
    out = [0] * 8

    def phi(offset, coefficient):
        if j ^ k == 1:
            out[i + offset] ^= coefficient
        if i ^ k == 1:
            out[j + offset] ^= coefficient

    block = c - k
    if a >= 4:  # MM
        if p and c < 4:
            out[k + 4] ^= h
    elif b >= 4:  # VM
        phi(block, h)
        if p:
            out[c] ^= (y if c < 4 else x) ^ z
        if c < 4:
            if (i ^ j) & 1:
                phi(4, h << 5)
            if p and (k ^ 1 ^ i) & 1:
                out[k + 4] ^= h << 5
    else:  # VV
        if not (i ^ j) & 1:
            phi(block, h << 5)
        if p:
            if c >= 4:
                out[k] ^= h
            out[c] ^= ((x if c < 4 else y) ^ z) << 5
            if (i ^ k) & 1:
                out[c] ^= h << 5
    return tuple((i, v) for i, v in enumerate(out) if v)


@lru_cache(None)
def multiply(x, y):
    result = 0
    for i in range(10):
        if x >> i & 1:
            for j in range(10):
                if y >> j & 1:
                    result ^= 1 << (10 * min(i, j) + max(i, j))
    return result


def verify():
    letters = range(8)
    for a, b, c in product(letters, repeat=3):
        assert not triple(1, a, 1, a, 4, c)
        assert not triple(1, a, 2, b, 1, a)  # ad of a basis letter squares to zero
        value = triple(1, a, 2, b, 4, c)
        assert value == triple(2, b, 1, a, 4, c)
        total = [0] * 8
        for term in (value, triple(2, b, 4, c, 1, a), triple(4, c, 1, a, 2, b)):
            for u, f in term:
                total[u] ^= f
        assert not any(total), (a, b, c, total)
    print("512 triples: alternating bracket, symmetry, cyclic identity, basis squares")
    for a, b, c, d, e in product(letters, repeat=5):
        total = [0] * 8
        for u, f in triple(4, c, 8, d, 16, e):
            for v, g in triple(1, a, 2, b, 28, u):
                total[v] ^= multiply(f, g)
        for u, f in triple(1, a, 2, b, 4, c):
            for v, g in triple(7, u, 8, d, 16, e):
                total[v] ^= multiply(f, g)
        for u, f in triple(1, a, 2, b, 8, d):
            for v, g in triple(4, c, 11, u, 16, e):
                total[v] ^= multiply(f, g)
        for u, f in triple(1, a, 2, b, 16, e):
            for v, g in triple(4, c, 8, d, 19, u):
                total[v] ^= multiply(f, g)
        assert not any(total), (a, b, c, d, e, total)
    print("32768 quintuples: derivation identity in F2[lambda_1,...,lambda_5,mu_1,...,mu_5]")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    verify()


def coordinate_changes():
    """Two local identities for note 219."""
    for a, b, c in product(range(8), repeat=3):
        def q(i):
            return int(i < 4) ^ int(i % 4 < 2)

        # lambda coefficients evaluated on the three letter offsets Q
        assert all(not (f & 31) for _, f in triple(q(a), a, q(b), b, q(c), c))

        # Inverse and forward shear are equal. Blocks of ten bits index
        # successive powers of the formal shear parameter.
        def shear(i):
            return (i, i + 4) if i in (1, 2) else (i,)

        total = [0] * 8
        for A, B, C in product(shear(a), shear(b), shear(c)):
            power = (A != a) + (B != b) + (C != c)
            for u, f in triple(1, A, 2, B, 4, C):
                for v in shear(u):
                    total[v] ^= f << (10 * (power + (v != u)))
        for u, f in triple(1, a, 2, b, 4, c):
            total[u] ^= f ^ ((f >> 5) << 10)  # mu -> mu + parameter * lambda
        assert not any(total), (a, b, c, total)
    print("512 triples: letter offsets and polynomial shear identity")


if __name__ == "__main__":
    coordinate_changes()
