"""Note 267. Five explicit coordinates for the external character of a 124-section.
Requires notes 260, 263 and 265, including the two tables negative124_{0,1}.txt.
Run with Python 3 and assertions enabled. GF64 arithmetic is exact.
"""
from sections265 import add, bracket, gf, put, space0, read_B
from pathlib import Path
from model124 import combinations
from negative124 import verify
from functools import reduce
from operator import xor
inv = [0] + [r.index(1) for r in gf[1:]]
rt = [next((i for i in range(64) if gf[i][i] == j)) for j in range(64)]

def dot(x, y):
    return reduce(xor, (gf[c][d] for c, d in zip(x, y)), 0)

def mm(X, Y):
    return [[dot(row, col) for col in zip(*Y)] for row in X]

def invmat(a):
    n = len(a)
    M = [r + [int(i == j) for j in range(n)] for i, r in enumerate(a)]
    for i in range(n):
        k = next((k for k in range(i, n) if M[k][i]))
        M[i], M[k] = (M[k], M[i])
        M[i] = [gf[inv[M[i][i]]][u] for u in M[i]]
        for k in range(n):
            if k != i:
                M[k] = [x ^ gf[M[k][i]][y] for x, y in zip(M[k], M[i])]
    return [r[n:] for r in M]

def nilpart(op):
    a = mm(op, op)
    assert all((a[i][j] == (a[0][0] if i == j else 0) for i in range(8) for j in range(8)))
    s = rt[a[0][0]]
    return [[c ^ (s if i == j else 0) for j, c in enumerate(r)] for i, r in enumerate(op)]

def comb(y, col):
    a = {}
    for i, c in y.items():
        add(a, col[i], c)
    return a

def sq(x, t, s):
    r = {}
    for i, c in x.items():
        add(r, s[i], gf[c][c])
        for j, d in x.items():
            if j > i and t[i][j]:
                add(r, t[i][j], gf[c][d])
    return r

def null(p, n=124):
    for i in range(n):
        if i not in p:
            v = {i: 1}
            for h, row in sorted(p.items()):
                c = reduce(xor, (gf[b][v.get(j, 0)] for j, b in row.items()), 0)
                if c:
                    v[h] = c
            yield v

# For each nonzero i, use the first successive independent labels j,k,l.
# Each output row is a vector y + sqrt_T(y^[2]) in the coordinates of S.
def rows(t, s, sp):
    T = sp[0]

    def red(b):
        piv = {}
        for i, v in enumerate(b):
            put(piv, {**v, -1 - i: 1})

        def coord(y):
            r = y.copy()
            for i, w in sorted(piv.items(), reverse=True):
                if i in r:
                    add(r, w, r[i])
            assert all((i < 0 for i in r))
            return [r.get(-1 - i, 0) for i in range(4)]
        return coord
    coord = red(T)
    coord2 = red([sq(x, t, s) for x in T])

    def label(x):
        k = next(iter(x))
        return [gf[inv[x[k]]][bracket(t, x, y).get(k, 0)] for y in T]
    weights = {i: label(col[0]) for i, col in sp.items() if i}
    for i, W in sp.items():
        if not i:
            continue
        j = next((j for j in weights if j != i))
        k = next((k for k in weights if k not in (i, j, i ^ j)))
        l = next((l for l in weights if l not in (i, j, i ^ j, k, i ^ k, j ^ k, i ^ j ^ k)))
        gram = [[coord(bracket(t, y, z)) for z in W] for y in W]
        forms = {a: [[dot(weights[a], v) for v in r] for r in gram] for a in (j, k, l)}
        bi = invmat(forms[j])
        N = nilpart(mm(bi, forms[k]))
        M = nilpart(mm(bi, forms[l]))
        bmn = mm(forms[l], N)
        assert all((bmn[h][h] == 0 for h in range(8)))
        assert mm(N, M) == mm(M, N)
        assert all((bmn[h][g] == bmn[g][h] for h, g in combinations(range(8), 2)))
        for op in (N, M):
            for col in zip(*op):
                y = comb(dict(enumerate(col)), W)
                c = coord2(sq(y, t, s))
                d = comb(dict(enumerate([rt[v] for v in c])), T)
                assert sq(d, t, s) == sq(y, t, s)
                r = y.copy()
                add(r, d)
                assert not sq(r, t, s)
                yield r

def wt(t, T, x):
    k = next(iter(x))
    return [gf[inv[x[k]]][bracket(t, x, y).get(k, 0)] for y in T]

def toroids(t, s, sp):
    T = sp[0]
    B = invmat([wt(t, T, sp[i][0]) for i in [1, 2, 4, 48]])
    Y = [comb(dict(enumerate(col)), T) for col in zip(*B)]
    assert all((sq(y, t, s) == y for y in Y))
    return Y

# The two new tori are obtained separately from the original one.
def switch(t, s, sp, i, cv):
    T = toroids(t, s, sp)
    x = comb(dict(enumerate(cv)), sp[i])
    v = sq(x, t, s)
    d = {c ^ gf[c][c]: c for c in range(64)}

    def ev(b, y):
        return wt(t, [y], sp[b][0])[0]
    c = [ev(l, v) for l in [1, 2, 4, 48]]
    u = comb({j: d[b] for j, b in enumerate(c)}, T)
    if ev(i, u):
        add(u, next((y for y in T if ev(i, y))))
    assert ev(i, u) == 0 and all((ev(b, u) != 1 for b in sp if b))
    w = sq(u, t, s)
    add(w, u)
    assert w == v
    y = x.copy()
    add(y, u)
    r = {}
    for b, col in sp.items():
        new = []
        for v in col:
            w = v.copy()
            add(w, bracket(t, y, v))
            new.append(w)
        r[b] = new
    return r

# Verify the full ordered eigenspace decomposition, also after each switch.
def check_marking(t, s, sp):
    T = toroids(t, s, sp)
    piv = {}
    for b, col in sp.items():
        assert len(col) == (8 if b else 4)
        vals = wt(t, T, col[0])
        assert vals == [b >> k & 1 for k in range(3)] + [int(b >= 48)]
        for x in col:
            put(piv, x)
            for y, c in zip(T, vals):
                assert bracket(t, x, y) == (x if c else {})
    assert len(piv) == 124

def read_A():
    T = [[{} for _ in range(124)] for _ in range(124)]
    for row in Path(__file__).with_name('negative124_0.txt').read_text().splitlines():
        i, j, *v = map(int, row.split())
        assert 0 <= i < j < 124 and (not T[i][j])
        T[i][j] = T[j][i] = dict(zip(v[::2], v[1::2]))
    return T
moves = [[(48, [10, 50, 35, 30, 27, 53, 35, 57]), (50, [26, 12, 62, 3, 49, 55, 0, 57])], [(48, [40, 26, 61, 56, 33, 7, 1, 11]), (50, [13, 49, 37, 63, 2, 41, 51, 36])]]

def check(t, steps):
    s = verify(t)
    sp = space0(t, s)
    p = {}
    for j in range(3):
        q = sp if not j else switch(t, s, sp, *steps[j - 1])
        check_marking(t, s, q)
        for x in rows(t, s, q):
            put(p, x)
        print('rank', len(p), flush=True)
        assert len(p) == [90, 118, 119][j]
    result = list(null(p))
    print('annihilator', result, flush=True)
    return result
if __name__ == '__main__':
    for t, steps in zip((read_A(), read_B()), moves):
        check(t, steps)
