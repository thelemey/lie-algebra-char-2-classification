"""Checks for notes 225-226. Run python3 ordinary124.py without -O.

No stored tables. Coefficients in F8 use the conventions of note 220.
The structural identities are checked in the coordinate ring of the quadric.
The invariant ranks use six representatives and a boundary check over F8.
"""
from itertools import combinations
from graded124 import index, weight
from lifts124 import compute, compose, TAIL
from model59 import Rows, addto, mul
from orbit124 import check, coordinates, inverse, square, plus

back = inverse(coordinates)
root = {square(a): a for a in range(8)}
witness = (4, 5, 7, 60)
assert [weight[i] for i in witness] == [1, 2, 4, 8]


def evaluate(poly, z):
    out = 0
    for mon, c in poly.items():
        for i in mon:
            c = mul[c][z[i]]
        out ^= c
    return out


def point(a, b, R, l=0, m=0, S=0):
    # ell=(l,0,0,0), m-vector=(0,m,0,0)
    v = [a, b, l, 0, 0, 0, 0, m, 0, 0, R, S]
    z = [evaluate({(i,): c for i, c in row.items()}, v) for row in back]
    assert evaluate({**TAIL, (11, 11): 1}, z) == 0
    return z


def square_coefficients(terms, i, d):
    return [compose(terms, i, j, i, d).get(j, {}) for j in witness]


def switch_identities(terms):
    V = lambda a, i: index["v", a, i]
    M = lambda a, i: index["m", a, i]
    x = index["x", 1, 0]
    assert x == 4
    C = terms[1]
    Q = square_coefficients(terms, x, 4)
    assert not Q[0] and not Q[3]
    for j in range(1, 8):
        r, s = index["y", j, (0, 1)], index["y", j, (2, 3)]
        for t in range(4):
            for i in range(60, 124):
                u, v = terms[t][r][i], terms[t][s][i]
                vec = {k: plus(u.get(k, {}), v.get(k, {})) for k in set(u) | set(v)}
                vec = {k: p for k, p in vec.items() if p}
                name = "v" if i < 92 else "m"
                a = weight[i] ^ 8
                assert vec == ({index[name, a ^ j, i % 4]: {(): 1}} if not t else {})
    for a in range(8):
        f = plus(*(Q[j] for j in range(3) if a >> j & 1))
        for i in range(4):
            v, w = V(a, i), M(a, i)
            assert terms[0][x][w] == {V(a ^ 1, i): {(): 1}}
            assert not C[x][w] and not C[x][v]
            assert terms[2][x][v] == ({M(a ^ 1, i): f} if f else {})
            for h in range(4):
                pair = (i ^ h == 1)
                e = {1: {(0,): 1}, 2: {(1,): 1}}
                const = {(j-1,): 1 for j in [1, 2] if a >> j & 1}
                if const:
                    e[3] = const
                assert C[v][V(a, h)] == (e if pair else {})
                h0 = {0: {(): 1}, 1: {(): 2}, 2: {(): 4}}
                if a:
                    h0[3] = {(): a}
                assert terms[0][v][M(a, h)] == (h0 if pair else {})
    print("Scalar shifts, x_1 actions and all odd equal-weight brackets checked")
    squares = square_coefficients(terms, 60, 2)
    for args, expected, v2 in [
        ((1, 0, 1, 0, 0, 1), [0, 0, 0, 0], [0, 0, 0, 0]),
        ((1, 0, 1, 0, 1, 1), [0, 0, 0, 0], [0, 0, 0, 0]),
        ((1, 0, 0, 1, 1), [0, 4, 5, 0], [0, 6, 2, 0]),
        ((0, 0, 1, 1, 0), [0, 0, 3, 0], [0, 6, 2, 0]),
    ]:
        z = point(*args)
        assert [evaluate(p, z) for p in Q] == expected
        assert [evaluate(p, z) for p in squares] == v2
    print("Four specialized square calculations checked")


def ambient_table(terms, z):
    ad = [[{} for j in range(124)] for i in range(124)]
    for i, j in combinations(range(124), 2):
        r = {}
        for term in terms:
            addto(r, {k: evaluate(f, z) for k, f in term[i][j].items()})
        ad[i][j] = ad[j][i] = r
    return ad


def bracket(ad, u, v):
    r = {}
    for i, p in u.items():
        for j, q in v.items():
            addto(r, ad[i][j], mul[p][q])
    return r


def quotient(row, diagonal):
    r = row.copy()
    for j, v in sorted(diagonal.pivots.items(), reverse=True):
        if j in r:
            addto(r, v, r[j])
    return r


def intrinsic_rank(terms, z):
    ad = ambient_table(terms, z)
    diagonal = Rows()
    for i, j in combinations(range(4, 124), 2):
        if weight[i] == weight[j]:
            diagonal.insert(ad[i][j])
    # The simple derived algebra is the direct sum of all nonzero
    # weights and the span of the equal-weight brackets in the torus.
    L = list(diagonal.pivots.values()) + [{i: 1} for i in range(4, 124)]
    sq = []
    for i in range(124):
        values = {}
        for h, j in enumerate(witness):
            row = {}
            for k, f in ad[i][j].items():
                addto(row, ad[i][k], f)
            assert set(row) <= {j}
            if row:
                values[h] = row[j]
        sq.append(quotient(values, diagonal))
    # Frobenius linearization of [x,y]^[2] mod L.
    matrix = Rows()
    for x in L:
        row = {}
        for j, y in enumerate(L):
            v = {}
            for i, f in bracket(ad, x, y).items():
                addto(v, sq[i], square(f))
            for h, c in v.items():
                row[4*j+h] = root[c]
        matrix.insert(row)
    return len(L), len(matrix)


def verify(terms):
    check(terms)
    switch_identities(terms)
    print("a b R ell0 m1 | dim L | rank | radical dimension")
    for args, expected in [
        ((0, 0, 0, 0, 0), (122, 10)),
        ((0, 0, 0, 0, 1), (122, 15)),
        ((0, 0, 1, 0, 0), (122, 21)),
        ((1, 0, 0, 0, 0), (123, 8)),
        ((0, 1, 0, 0, 0), (123, 12)),
        ((0, 1, 1, 0, 0), (123, 14)),
    ]:
        n, r = intrinsic_rank(terms, point(*args))
        print(*args, "|", n, "|", r, "|", n-r)
        assert (n, r) == expected
    assert intrinsic_rank(terms, point(1, 0, 0, m=1)) == (123, 12)
    print("Boundary case a=1, b=R=0, m nonzero: rank 12")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    verify(compute())
