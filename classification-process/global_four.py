"""Notes 105-108. Exact parameters and brackets over GF(256).
The operator matrices describe solutions over the algebraic closure.
Frobenius powers in these matrices are formal and never reduced modulo 8.
"""
from functools import reduce
from itertools import combinations, combinations_with_replacement, product
from operator import xor

if not __debug__:
    raise RuntimeError("Run without -O")


def total(it):
    return reduce(xor, it, 0)


def field():
    exp, log, x = [], {}, 1
    for i in range(255):
        assert x and x not in log
        exp.append(x)
        log[x] = i
        x = (x << 1) ^ (0x11d if x & 128 else 0)
    assert x == 1
    return [[exp[(log[i]+log[j]) % 255] if i and j else 0 for j in range(256)]
            for i in range(256)]


T = field()
sq = [T[x][x] for x in range(256)]
root = [sq.index(x) for x in range(256)]


def inv(a):
    return T[a].index(1)


def dot(a, b):
    return total(T[x][y] for x, y in zip(a, b, strict=True))


def frob(x, d):
    for _ in range(d % 8):
        x = sq[x]
    return x


# Operators are tuples of coefficients in increasing Frobenius degree.
def trim(a):
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def plus(a, b):
    u, v = (a, b) if len(a) >= len(b) else (b, a)
    out = list(u)
    for i, t in enumerate(v):
        out[i] ^= t
    return trim(out)


def compose(a, b):
    if not a or not b:
        return ()
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] ^= T[x][frob(y, i)]
    return trim(c)


def evaluate(a, x):
    return total(T[c][frob(x, i)] for i, c in enumerate(a))


def diagonal(A, following=(), reconstruction=None):
    """In-place diagonalization. Row operations transport the following map.
    Column operations may be recorded in a map back to the original variables.
    """
    rows, cols = len(A), len(A[0])
    h = 0
    while h < min(rows, cols):
        entries = ((len(A[i][j]), i, j) for i in range(h, rows)
                   for j in range(h, cols) if A[i][j])
        _, i, j = min(entries, default=(0, None, None))
        if i is None:
            break
        A[i], A[h] = A[h], A[i]
        for row in following:
            row[i], row[h] = row[h], row[i]
        for row in A:
            row[j], row[h] = row[h], row[j]
        if reconstruction is not None:
            for row in reconstruction:
                row[j], row[h] = row[h], row[j]
        p = A[h][h]
        for i in range(h+1, rows):
            while len(A[i][h]) >= len(p):
                d = len(A[i][h])-len(p)
                c = T[A[i][h][-1]][inv(frob(p[-1], d))]
                u = (0,)*d+(c,)
                A[i] = [plus(x, compose(u, y)) for x, y in zip(A[i], A[h])]
                for row in following:
                    row[h] = plus(row[h], compose(row[i], u))
        if any(A[i][h] for i in range(h+1, rows)):
            continue
        for j in range(h+1, cols):
            while len(A[h][j]) >= len(p):
                d = len(A[h][j])-len(p)
                c = frob(T[A[h][j][-1]][inv(p[-1])], 1-len(p))
                u = (0,)*d+(c,)
                for row in A:
                    row[j] = plus(row[j], compose(row[h], u))
                if reconstruction is not None:
                    for row in reconstruction:
                        row[j] = plus(row[j], compose(row[h], u))
        if not any(A[h][j] for j in range(h+1, cols)):
            h += 1
    assert all(not c or i == j < h for i, row in enumerate(A) for j, c in enumerate(row))
    return [A[i][i] for i in range(h)]


def at(v, mask):
    return total(x for s, x in enumerate(v) if mask >> s & 1)


def add(v, w, c=1):
    return tuple(x ^ T[y][c] for x, y in zip(v, w, strict=True))


def scale(v, c):
    return tuple(T[x][c] for x in v)


class Data:
    def __init__(self, h, k, z, q):
        self.forms = h, k, z, q
        n = self.n = len(h)
        assert all(len(v) == n for v in self.forms)
        self.V = range(1, 1 << n)
        self.I = range(n)
        self.bit = [1 << i for i in self.I]
        self.zero = (0,)*n
        self.pairs = list(combinations_with_replacement(self.I, 2))
        self.Midx = list(product(self.I, range(2, n)))
        self.size = len(self.pairs)+len(self.Midx)
        self.h = {i: add(scale(h, at(k, i)), k, at(h, i)) for i in self.V}
        assert all(self.beta(i, j) for i, j in combinations(self.V, 2))
        self.K = [scale(self.d(1, 2, t), inv(self.beta(1, 2))) for t in self.bit[2:]]
        self.r = {i: scale(h, inv(at(h, i))) if at(h, i) else scale(k, inv(at(k, i)))
                  for i in self.V}
        self.z = {i: add(z, self.r[i], at(z, i)) for i in self.V}
        self.t = {i: add(q, self.r[i], at(q, i)^1) for i in self.V}
        self.witness = self.triples()

    def beta(self, i, j):
        return at(self.h[i], j)

    def d(self, i, j, l):
        b, c, e = self.beta(j, l), self.beta(l, i), self.beta(i, j)
        return tuple((b if t & i else 0) ^ (c if t & j else 0) ^ (e if t & l else 0)
                     for t in self.bit)

    def triples(self):
        # A basis of cubic tests from note 108. No enumeration of all subspaces.
        w = self.bit[2:]
        out = [self.d(1, 2, total(s)) for j in (1, 2, 3) for s in combinations(w, j)]
        out += [self.d(1, i, j) for i, j in combinations(w, 2)]
        return out

    def equations(self):
        _, _, z, q = self.forms
        A = []
        for x in self.witness:
            l, u = dot(q, x), dot(z, x)
            x2 = tuple(sq[a] for a in x)
            y = add(x2, x, l)
            row = []
            for i, j in self.pairs:
                xy = T[x[i]][x[j]]
                lin = T[u][xy]
                quad = T[l][xy] ^ T[x2[i]][x[j]] ^ T[x2[j]][x[i]]
                row.append(trim([lin, quad]))
            row += [trim([T[y[i]][x[j]]]) for i, j in self.Midx]
            A.append(row)
        return A

    def changes(self):
        h, k, z, q = self.forms
        cols = []
        for i, f in product(self.I, range(3)):
            v = (h, k, q)[f]
            a = int(f == 2)
            col = []
            for j, t in self.pairs:
                c = 0
                if i == j:
                    c ^= v[t]
                if i == t:
                    c ^= a if j == t else v[j]
                col.append(trim([c]))
            vf = tuple(sq[x] for x in v)
            for s, t in self.Midx:
                d = self.K[t-2]
                col.append(trim([dot(z, d) if a else 0, dot(vf, d) ^ (dot(q, d) if a else 0)])
                           if s == i else ())
            cols.append(col)
        return [list(row) for row in zip(*cols)]

    def parameters(self):
        psi, delta = self.equations(), self.changes()
        X = [[(1,) if i == j else () for j in range(self.size)] for i in range(self.size)]
        d1 = diagonal(delta, psi + X)
        skip = len(d1)
        assert not any(c for row in psi for c in row[:skip])
        psi = [row[skip:] for row in psi]
        X = [row[skip:] for row in X]
        d2 = diagonal(psi, reconstruction=X)
        return d1, d2, X

    def representative(self, params, Y):
        d1, d2, X = params
        assert len(Y) == self.size-len(d1)
        assert all(evaluate(p, v) == 0 for p, v in zip(d2, Y))
        data = [total(evaluate(c, v) for c, v in zip(row, Y)) for row in X]
        assert all(not total(evaluate(c, v) for c, v in zip(row, data)) for row in self.equations())
        return data


def example(n, mode):
    h = tuple(1 << i for i in range(n))
    k = tuple(sq[x] for x in h)
    z = tuple(sq[x] for x in k)
    q = [(0,)*n, z, add(tuple(sq[x] for x in z), z, n-3)][mode]
    return Data(h, k, z, q)


class Lift:
    """Homogeneous table. Blocks have coordinates e,s,t,u. The zero block uses
    the ambient n coordinates of H in the diagonal torus."""
    def __init__(self, base, data):
        self.base = B = base
        self.n = B.n
        self.data = data
        self.p = {}
        self.R = {}
        assert len(data) == B.size
        for i in B.V:
            p = total(c for (a, b), c in zip(B.pairs, data)
                      if B.bit[a] & i and B.bit[b] & i)
            self.p[i] = p
            v = [0]*B.n
            for (a, b), c in zip(B.Midx, data[len(B.pairs):]):
                if B.bit[a] & i:
                    v[b] ^= c
            P = add(v, B.r[i], sq[p] ^ at(v, i))
            self.R[i] = add(P, tuple(sq[x] for x in B.r[i]), sq[p])
            assert not at(self.R[i], i)
        self.w = {}
        self.matrix = {}
        self.basis = [(i, s) for i in B.V for s in range(4)]
        self.build()

    def f(self, i, j):
        B = self.base
        return (self.p[i^j] ^ self.p[i] ^ self.p[j] ^
                T[self.p[i]][at(B.r[i], j)] ^ T[self.p[j]][at(B.r[j], i)])

    def coordinates(self, i, j):
        # Split f_st by putting all of it on the larger index s.
        B = self.base
        l = i ^ j
        x = self.f(i, j) if i > j else 0
        y = self.f(i, l) if i > l else 0
        u = x ^ y
        b = B.beta(i, j)
        v = T[x ^ T[u][at(B.t[i], j)]][inv(b)]
        d = T[inv(b)][at(self.R[i], j) ^ sq[x] ^ T[u][x ^ at(B.z[i], j)]]
        # w_i = v h_i + u t_i. The change of basis is an involution.
        return v, u, d

    def build(self):
        B = self.base
        q = B.forms[3]
        for i in B.V:
            for j in B.V:
                if i == j:
                    continue
                v, u, d = self.coordinates(i, j)
                assert (v, u, d) == self.coordinates(i, i^j)
                self.w[i, j] = v, u, d
                w = add(add(B.z[i], B.h[i], v), B.t[i], u)
                self.matrix[i, j] = [(0, B.zero, 1), (0, B.h[i], u),
                                      (0, B.t[i], v), (1, w, d)]
        self.table = {}
        for x, y in combinations(self.basis, 2):
            (i, s), (j, t) = x, y
            l = i ^ j
            if i == j:
                out = {(0, 3): B.h[i], (1, 2): B.h[i], (2, 3): B.z[i]}.get((s, t), B.zero)
            else:
                a, v, b = self.matrix[i, j][s]
                c, w, d = self.matrix[j, i][t]
                vj, wi = at(v, j), at(w, i)
                A = T[vj][c] ^ T[wi][a]
                E = T[at(w, l)][b] ^ T[at(v, l)][d]
                G = add(add(scale(q, B.beta(i, j)), B.h[i], at(q, j)), B.h[j], at(q, i))
                W = add(scale(w, vj), v, wi)
                W = add(add(W, add(B.h[j], G), T[b][c]), add(B.h[i], G), T[a][d])
                U = at(W, l)
                F = add(add(W, B.t[l], U), B.z[l], A)
                V = T[at(F, i)][inv(B.beta(i, j))]
                assert F == scale(B.h[l], V)
                p, r, h = self.w[l, i]
                out = (E ^ T[U][p] ^ T[V][r] ^ T[A][h], V ^ T[A][p], U ^ T[A][r], A)
            self.table[x, y] = self.table[y, x] = tuple((k, a) for k, a in enumerate(out) if a)
        for x in self.basis:
            self.table[x, x] = ()
