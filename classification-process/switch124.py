"""Six changes of filtration over F8, checking every bracket in each case.
Run python3 switch124.py. Notes 225 and 226 give the general proof.
"""
from functools import reduce
from itertools import combinations
from operator import xor
from graded124 import basis, degree, weight, index, Table
from lifts124 import compute
from model59 import addto, mul, inv
from ordinary124 import ambient_table, point, square_coefficients, evaluate
from orbit124 import inverse, scale, square, project


def change(terms, args, move):
    a, b, _, _, _, _ = args
    z = point(*args)
    old = ambient_table(terms, z)
    u, c1, c2 = move
    q = [evaluate(p, z) for p in square_coefficients(terms, 4, 4)]
    Q = [reduce(xor, (q[j] for j in range(3) if i >> j & 1), 0) for i in range(8)]
    mu = [mul[a][square(i) ^ i] ^ mul[b][square(square(i)) ^ i] for i in range(8)]
    c = [(c1 if i & 2 else 0) ^ (c2 if i & 4 else 0) for i in range(8)]
    assert all(square(c[i]) ^ c[i] == mul[square(u)][Q[i]] for i in range(8))
    f = [i ^ c[i] ^ mul[u][mu[i]] for i in range(8)]
    assert len(set(f)) == 8 and 1 not in c

    def br(x, y):
        r = {}
        for i, t in x.items():
            for j, s in y.items():
                addto(r, old[i][j], mul[t][s])
        return r

    # Rows of E are the new basis vectors expressed in the original basis.
    E = [{} for _ in basis]
    E[3] = {3: 1}
    for bit in range(3):
        for j in range(3):
            if f[1 << j] >> bit & 1:
                addto(E[bit], {j: 1})
                if j == 0:
                    addto(E[bit], {4: u, 1: c1, 2: c2})
    for i in range(8):
        for r in range(4):
            for src, dst, h in [('v', 'm', mul[u][Q[i]]), ('m', 'v', u)]:
                E[index[src, f[i], r]] = {
                    index[src, i, r]: 1 ^ c[i], index[src, i ^ 1, r]: c[i],
                    index[dst, i, r]: h, index[dst, i ^ 1, r]: h}

    for k in range(4, 60):
        name, j, p = basis[k]
        left, right = {'x': 'vv', 's': 'mm', 'y': 'vm'}[name]
        r, s = p if name == 'y' else (0, 1)
        E[k] = scale(br(E[index[left, 0, r]], E[index[right, j, s]]), inv[j])
    rev = inverse(E)
    graded = Table().ad
    new = [[{} for j in range(124)] for i in range(124)]
    for i, j in combinations(range(124), 2):
        r = {}
        for v, t in br(E[i], E[j]).items():
            addto(r, rev[v], t)
        new[i][j] = new[j][i] = r
        low = {}
        for h, t in r.items():
            assert weight[h] == weight[i] ^ weight[j]
            inc = degree[h] - degree[i] - degree[j]
            assert inc in (0, 2, 4, 6)
            if inc == 0:
                low[h] = t
        assert low == graded[i][j], (args, i, j, r)
        if i < 4:
            assert r == low
    return new


def labels(ad):
    def proj(values):
        return tuple(v.get(0, 0) for v in project([{0: t} for t in values]))

    def X(j):
        return index['x', j, 0]

    def V(i, r):
        return index['v', i, r]

    def P(j, i):
        return ad[X(j)][V(i, 0)].get(V(i ^ j, 0), 0)

    a, b = proj([ad[V(0, 0)][V(0, 1)].get(i, 0) for i in range(3)])
    R = set()
    for j in range(2, 8):
        v, w = proj([P(j, i) ^ P(1, i) ^ P(j, 0) ^ P(1, 0) for i in [1, 2, 4]])
        h = mul[inv[j ^ 1]][w ^ mul[inv[j] ^ 1][b]]
        assert v == mul[inv[j] ^ 1][a] ^ mul[mul[j][square(j)] ^ 1][h]
        R.add(h)
    assert len(R) == 1
    m = []
    for r in range(4):
        i = V(0, r)
        values = []
        for j in [4, 5, 7]:
            row = {}
            for v, t in ad[i][j].items():
                addto(row, ad[i][v], t)
            assert set(row) <= {j}
            values.append(row.get(j, 0))
        m.append(proj(values)[1])
    return a, b, R.pop(), tuple(m)


def test_changes(terms):
    for args, move in [
            ((0, 0, 1, 1, 0, 0), (6, 0, 2)),
            ((1, 0, 1, 0, 0, 1), (1, 0, 0)),
            ((1, 0, 1, 0, 1, 1), (1, 0, 0)),
            ((1, 0, 0, 1, 1, 0), (2, 2, 4)),
            ((0, 1, 0, 0, 0, 0), (1, 0, 6)),
            ((0, 1, 1, 1, 2, 0), (3, 6, 2))]:
        a, b, R, m = labels(change(terms, args, move))
        print(args, move, "->", (a, b, R, m))
        if args[:2] == (0, 0):
            assert not a and not b and R and any(m)
        elif args[:3] == (1, 0, 1):
            assert b and R
        elif not args[2]:
            assert a and b and not R
        else:
            assert a and b and mul[a][R] == square(b)
    print("Six invertible changes of basis and 45756 brackets checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    test_changes(compute())
