"""Coordinates for the filtered orbits in notes 223-224.

Run with Python >= 3.9 without -O. This reuses the full calculation in
lifts124.py. All identities are polynomial or linear in the parameters,
not a sample of points over F8. Field elements use the bit order of note 220.
"""
from graded124 import basis, index, weight
from model59 import Rows, mul, inv, addto
from lifts124 import TAIL, compute, compose


def scale(row, c):
    return {i: mul[c][v] for i, v in row.items()} if c else {}


def plus(*rows):
    out = {}
    for row in rows:
        addto(out, row)
    return out


def square(a):
    return mul[a][a]


def inverse(rows):
    echelon = Rows()
    for i, row in enumerate(rows):
        assert echelon.insert({**row, -1-i: 1})
    result = []
    for j, row in sorted(echelon.pivots.items()):
        assert j == len(result)
        value = {-1-i: f for i, f in row.items() if i < 0}
        for i, f in row.items():
            if 0 <= i < j:
                addto(value, result[i], f)
        result.append(value)
    return result


def substitution(poly, change):
    result = {}
    for (i, j), c in poly.items():
        for u, f in change[i].items():
            for v, g in change[j].items():
                pair = tuple(sorted((u, v)))
                addto(result, {pair: mul[c][mul[f][g]]})
    return result


# Coordinates in the order a, b, l_0,...,l_3, m_0,...,m_3, R, S.
ij = [(3, 8), (5, 10), (2, 7), (4, 9)]
coordinates = [
    {0: 6, 1: 4}, {0: 2, 1: 6},
    *({i: 7, j: 6} for i, j in ij),
    *({i: 4, j: 5} for i, j in ij),
    {0: 4, 1: 2, 6: 4, 11: 6},
    {0: 6, 1: 4, 6: 7, 11: 3}
]


def project(values):
    """Coefficients of D^2,D^4 modulo kD for values at 1,omega,omega^2."""
    u, v, w = values
    second, third = plus(v, scale(u, 2)), plus(w, scale(u, 4))
    a, b = square(2) ^ 2, square(4) ^ 4
    c, d = square(square(2)) ^ 2, square(square(4)) ^ 4
    e = inv[mul[a][d] ^ mul[b][c]]
    return (plus(scale(second, mul[e][d]), scale(third, mul[e][c])),
            plus(scale(second, mul[e][b]), scale(third, mul[e][a])))


def linear(poly):
    assert all(len(key) == 1 for key in poly)
    return {key[0]: c for key, c in poly.items()}


def check(terms):
    back = inverse(coordinates)
    Q = substitution({**TAIL, (11, 11): 1}, back)
    assert Q == {(0, 10): 2, (1, 11): 2, (6, 7): 2, (8, 9): 2, (11, 11): 2}
    print("Invertible change of coordinates and reduced quadric checked")
    a, b, *_, R, S = coordinates
    C = terms[1]
    even = (1, 2, 4)

    def V(x, i):
        return index["v", x, i]

    def X(j):
        return index["x", j, 0]

    for x in range(8):
        for i in range(4):
            u = V(x, i)
            values = [linear(compose(terms, u, X(j), u, 2).get(X(j), {})) for j in even]
            assert project(values) == (coordinates[2+i], coordinates[6+i])
            for h in range(i+1, 4):
                values = [linear(C[u][V(x, h)].get(j, {})) for j in range(3)]
                assert project(values) == ((a, b) if i ^ h == 1 else ({}, {}))
    print("32 squares and 48 pairings checked modulo the derived graded algebra")

    def P(j, x, i, h):
        return linear(C[X(j)][V(x, i)].get(V(x ^ j, h), {}))

    # Modulo the D component and the term common to all nonzero j.
    for j in range(2, 8):
        for i in range(4):
            for h in range(4):
                def diff(x):
                    return plus(P(j, x, i, h), P(1, x, i, h),
                                P(j, 0, i, h), P(1, 0, i, h))
                values = [diff(x) for x in even]
                for x in range(8):
                    assert diff(x) == plus(*(values[k] for k in range(3) if x >> k & 1))
                wanted = (plus(scale(a, inv[j] ^ 1), scale(R, mul[j][square(j)] ^ 1)),
                          plus(scale(b, inv[j] ^ 1), scale(R, j ^ 1)))
                assert project(values) == (wanted if i == h else ({}, {}))
    print("All 96 matrix entries of the six symbol differences checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check(compute())
