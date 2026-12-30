"""Note 265. An ordinary invariant of two 60-dimensional sections of B.
Run in the directory containing model124.py, negative124.py, graded59_257.txt
and negative124_1.txt. Field elements of F64 are encoded by a+8*b (a+b*omega).
"""
from pathlib import Path
from model124 import field, mul, combinations
from negative124 import squares, F
gf = field(mul)

def put(piv, a):
    r = {j: t for j, t in a.items() if t}
    while r:
        j = max(r)
        c = r[j]
        if j not in piv:
            piv[j] = {k: gf[gf[c].index(1)][v] for k, v in r.items()}
            return
        add(r, piv[j], c)

def add(a, b, c=1):
    for j, t in b.items():
        d = a.get(j, 0) ^ gf[c][t]
        if d:
            a[j] = d
        else:
            a.pop(j, None)

def bracket(T, x, y):
    r = {}
    for i, c in x.items():
        for j, d in y.items():
            if T[i][j]:
                add(r, T[i][j], gf[c][d])
    return r

def space0(tab, sq):
    other = {54: 3, 7: 5, 42: 7, 27: 3, 35: 5, 37: 2, 1: 2, 6: 7, 25: 3, 58: 5, 4: 6, 43: 4, 20: 5, 50: 7, 14: 1}
    return newt(tab, sq, mul, other)

# Keep the kernel of one binary functional on the spectrum of h.
def section(tab, E, a):
    wts = [i for i in [*range(8), *range(48, 56)] if (i % 8 + (8 if i >= 48 else 0) & a).bit_count() % 2 == 0]
    assert len(wts) == 8
    assert all((wts[i ^ j] == wts[i] ^ wts[j] for i in range(8) for j in range(8)))
    if a == 8:
        assert all((max(v) < 60 for i in wts for v in E[i]))
    W = [i for i in wts for _ in E[i]]
    vecs = [v for i in wts for v in E[i]]
    piv = {}
    for j, v in enumerate(vecs):
        put(piv, {**v, -1 - j: 1})
    assert len(piv) == 60

    def red(v):
        while v and max(v) >= 0:
            k = max(v)
            add(v, piv[k], v[k])
        return {-1 - k: c for k, c in v.items()}
    T = [[{} for _ in W] for _ in W]
    for i, j in combinations(range(60), 2):
        T[i][j] = T[j][i] = red(bracket(tab, vecs[i], vecs[j]))
    w = [wts.index(i) for i in W]
    assert all((w[k] == w[i] ^ w[j] for i, j in combinations(range(60), 2) for k in T[i][j]))
    return (T, w)

# Construct all 16 eigenspaces of ad h and check the restricted powers of h.
def newt(tab, sq, m8, x):
    m = field(m8)
    inv = [0] + [r.index(1) for r in m[1:]]

    def add(a, b, c=1):
        for j, t in b.items():
            r = a.get(j, 0) ^ m[c][t]
            if r:
                a[j] = r
            else:
                a.pop(j, None)

    def br(a, b):
        r = {}
        for i, c in a.items():
            for j, d in b.items():
                if tab[i][j]:
                    add(r, tab[i][j], m[c][d])
        return r

    def square(x):
        r = {}
        for i, c in x.items():
            add(r, sq[i], m[c][c])
            for j, d in x.items():
                if j > i and tab[i][j]:
                    add(r, tab[i][j], m[c][d])
        return r

    def reduce(rows):
        p = {}
        for a in rows:
            a = {j: t for j, t in a.items() if t}
            while a:
                j = max(a)
                if j not in p:
                    p[j] = {i: m[t][inv[a[j]]] for i, t in a.items()}
                    break
                add(a, p[j], a[j])
        return p

    def null(rows):
        p = reduce(rows)
        for i in range(124):
            if i in p:
                continue
            u = {i: 1}
            for j, row in sorted(p.items()):
                c = 0
                for l, t in row.items():
                    c ^= m[t][u.get(l, 0)]
                if c:
                    u[j] = c
            yield u
    y = square(x)
    u = square(y)
    v = square(u)
    d = v.copy()
    add(d, x)
    assert list(d) == [59] and len(reduce([x, y, u, v])) == 4
    a = d[59]
    vals = list(range(8)) + [8 * a + i for i in range(8)]
    n = range(124)
    cols = [br(x, {i: 1}) for i in n]
    mat = [{j: b[i] for j, b in enumerate(cols) if i in b} for i in n]

    def space(l):
        rows = [r.copy() for r in mat]
        for j in n:
            add(rows[j], {j: l})
        return list(null(rows))
    eig = {i: space(i) for i in vals}
    assert a == 6
    assert [len(v) for v in eig.values()] == [4] + [8] * 15
    return eig

# Exact row reduction. Coefficients occupy separate bytes in an integer.
# Each pivot stores 64 multiples of the normalized row. Addition is XOR.
def fast(piv, a, positions):
    r = sum((c << 8 * positions[k] for k, c in a.items() if c))
    while r:
        j = (r.bit_length() - 1) // 8
        c = r >> 8 * j
        if j not in piv:
            v = r.to_bytes(j + 1, 'little')
            piv[j] = [int.from_bytes(v.translate(tab), 'little') for tab in pre[gf[c].index(1)]]
            return
        r ^= piv[j][c]
pre = [[bytes([*gf[gf[c][j]], *range(64, 256)]) for j in range(64)] for c in range(64)]

# Columns -1-l are Q_l. Column 128*i+h is the h-coordinate of D(e_i).
# Pivot on the largest index so we get both ranks in one pass.
def deriv(T, w):
    n = range(60)
    V = [[i for i in n if w[i] == h] for h in range(8)]
    p = {}
    cols = list(range(-60, 0)) + [i * 128 + j for i in n for j in V[w[i]]]
    assert len(set(cols)) == 524
    pos = {l: j for j, l in enumerate(cols)}
    for i, j in combinations(n, 2):
        targets = V[w[i] ^ w[j]]
        b = {k: {} for k in targets}
        for l in n:
            if T[i][l] and T[j][l]:
                for k, c in bracket(T, T[i][l], T[j][l]).items():
                    b[k][-1 - l] = c
        for k in targets:
            r = {l * 128 + k: c for l, c in T[i][j].items()}
            for h in V[w[i]]:
                if k in T[h][j]:
                    add(r, {i * 128 + h: T[h][j][k]})
            for h in V[w[j]]:
                if k in T[i][h]:
                    add(r, {j * 128 + h: T[i][h][k]})
            r.update(b[k])
            if r:
                fast(p, r, pos)
    return (sum((k >= 60 for k in p)), len(p))

def read_B():
    B = [[{} for _ in range(124)] for _ in range(124)]
    for row in Path(__file__).with_name('negative124_1.txt').read_text().splitlines():
        i, j, *v = map(int, row.split())
        assert 0 <= i < j < 124 and (not B[i][j]) and v and (len(v) % 2 == 0)
        B[i][j] = B[j][i] = dict(zip(v[::2], v[1::2]))
    assert [r[:60] for r in B[:60]] == F
    return B
if __name__ == '__main__':
    B = read_B()
    E = space0(B, squares)
    for a, expected in [(8, (451, 461)), (1, (451, 464))]:
        t, w = section(B, E, a)
        ranks = deriv(t, w)
        print('Hyperplane', a, 'ranks of delta and (delta,Q):', ranks, flush=True)
        assert ranks == expected

    # The positive point has the same squares on the first 60 vectors.
    from model124 import build, seed
    L = build(0)
    E = newt(L, squares, mul, seed)
    ranks = deriv(*section(L, E, 8))
    print("Inner section of L_0:", ranks)
    assert ranks == (451, 464)
