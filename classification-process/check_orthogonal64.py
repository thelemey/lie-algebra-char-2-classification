"""Note 149. Exact polynomial certificate, no external packages.
An integer represents a polynomial over F2, bit j is the coefficient of A^j.
"""
from itertools import combinations
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run without -O")


@lru_cache(None)
def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def unit(a):
    # Units after inverting A and A+1.
    if not a:
        return False
    while a % 2 == 0:
        a >>= 1
    while a > 1:
        if a.bit_count() % 2:
            return False
        q = 0
        while a:
            b = 1 << (a.bit_length()-2)
            a ^= b ^ (b << 1)
            q ^= b
        a = q
    return True


def add(row, j, a):
    b = row.get(j, 0) ^ a
    if b:
        row[j] = b
    else:
        row.pop(j, None)


def axpy(row, other, a=1):
    for j, b in other.items():
        add(row, j, mul(b, a))


def rank_bound(rows):
    # Eliminate a column only when a pivot is certified everywhere.
    pivots = []
    while rows:
        pivot = min(((len(r), a.bit_length(), i, k)
                     for i, r in enumerate(rows)
                     for k, a in r.items() if unit(a)), default=None)
        if pivot is None:
            raise RuntimeError(("uncertified", len(pivots), rows[:3]))
        _, _, i, k = pivot
        r = rows.pop(i)
        c = r.pop(k)
        pivots.append(c)
        new = []
        for v in rows:
            a = v.pop(k, 0)
            if a:
                v = {j: mul(c, b) for j, b in v.items()}
                axpy(v, r, a)
            if v:
                new.append(v)
        rows = new
    return len(pivots)


pairs = list(combinations(range(4), 2))
R = range(16)
zero = [{} for i in R]


def plus(a, b):
    c = [v.copy() for v in a]
    for v, w in zip(c, b):
        axpy(v, w)
    return c


def act(A, t):
    # The distinguished symplectic pair is t,t+1 in F. Columns are images.
    F = [[{} if m & (1 << i) else {m ^ (1 << i): 1}
          for m in R] for i in range(4)]
    H = {}
    for i, j in pairs:
        h = [{} for _ in R]
        for m in R:
            if i == (j ^ 1):
                add(h[m], m, A ^ (m.bit_count() % 2))
            for u, v in [(i, j), (j, i)]:
                q = 1 << (u ^ 1)
                if m & q:
                    axpy(h[m], F[v][m ^ q])
        H[i, j] = H[j, i] = h
        H[i, i] = H[j, j] = zero
    E = []
    for i in range(4):
        e = [{} for _ in R]
        for m in range(1, 16):
            q = m & -m
            j = q.bit_length()-1
            axpy(e[m], H[i, j][m ^ q])
            for k, d in e[m ^ q].items():
                axpy(e[m], F[j][k], d)
        E.append(e)
    # Represent p wedge q by its projection along the distinguished pair.
    Y = {(0, 1): zero}
    for i in range(4):
        Y[0, i+2] = E[i]
        Y[1, i+2] = F[i]
    for i, j in pairs:
        Y[i+2, j+2] = H[i, j]
    p = list(range(6))
    p[0], p[t] = p[t], p[0]
    p[1], p[t+1] = p[t+1], p[1]

    def M(i, j):
        return Y[tuple(sorted((p[i], p[j])))]

    return ([M(1, i+2) for i in range(4)] +
            [plus(M(i+2, j+2), M(0, 1) if i == (j ^ 1) else zero)
             for i, j in pairs] +
            [M(0, i+2) for i in range(4)])


def pair_action(X, Y, i, j):
    row = {}
    for s, d in X[i].items():
        add(row, 16*s+j, d)
    for s, d in Y[j].items():
        add(row, 16*i+s, d)
    return row


def evaluate(row, v):
    r = 0
    for i, b in row.items():
        r ^= mul(b, v.get(i, 0))
    return r


def certificate(c):
    X, Y, Z = act(2, 2), act(2, 4), act(c, 0)
    eqs = []
    for n in range(4, 14):
        assert Z[n][0] == ({0: c} if n in (4, 9) else {})
        for i in R:
            for j in R:
                row = pair_action(X[n], Y[n], i, j)
                if n in (4, 9):
                    add(row, 16*i+j, c)
                if row:
                    eqs.append(row)
    if c == 2:
        # Seed of (A+1)T.
        v = {42: 1, 168: 1, 107: 3, 233: 3}
        assert all(not evaluate(r, v) for r in eqs)
    rank = rank_bound(eqs)
    print("C =", "A" if c == 2 else "A+1", "rank =", rank)
    assert rank == (255 if c == 2 else 256)
    if c != 2:
        return
    T = [v]
    for m in range(1, 16):
        q = m & -m
        n = q.bit_length()-1
        col = {}
        for i in R:
            for j in R:
                add(col, 16*i+j, evaluate(pair_action(X[n], Y[n], i, j), T[m ^ q]))
        T.append(col)

    def jac(i, j, k, l):
        # Returns coefficients for t^2, zeta, and the moment-map term.
        r = 0
        for m in R:
            for u, v0 in [(i, j), (j, i)]:
                r ^= mul(T[m].get(16*u+k, 0), T[15-m].get(16*v0+l, 0))
        h = 0
        dual = [11, 10, 13, 12, 9, 8, 7, 6, 5, 4, 1, 0, 3, 2]
        for s in range(14):
            h ^= mul(X[s][i].get(15-j, 0), Y[dual[s]][k].get(15-l, 0))
        return r, int(i+j == k+l == 15), h

    for i, j in combinations(R, 2):
        for k, l in combinations(R, 2):
            r, z, h = jac(i, j, k, l)
            if unit(h) and not z:
                assert r == mul(5, h)
                print("fix t^2:", i, j, k, l, "coefficients", r, z, h)
                print("fix zeta:", 0, 15, 0, 15, jac(0, 15, 0, 15))
                u, z0, h0 = jac(0, 15, 0, 15)
                assert z0 == 1 and u == mul(5, h0 ^ 4)
                return
    raise AssertionError("no unit")


if __name__ == "__main__":
    certificate(2)
    certificate(3)
