"""Exact coefficient and incidence checks for notes 129-134 over GF(256).
Only weight-space parameter data are used by Graph. The integer 0..255
encoding and the binary bases agree with global_four.py.
"""
from itertools import combinations, product
from global_four import Data, T, add, dot, sq, inv, scale, total
from check_global_switch import samples, adapt, choices, switched, square, check_cubics
from check_global_growth import basis8
from check_orientation255 import oriented


def unit(n, i):
    return tuple(int(i == j) for j in range(n))


def rank(rows):
    return len(basis8(rows))


def kernel(rows, n):
    piv = {}
    for row in rows:
        for i in sorted(piv):
            row = add(row, piv[i], row[i])
        if any(row):
            i = next(i for i, t in enumerate(row) if t)
            piv[i] = scale(row, inv(row[i]))
    basis = []
    for i in range(n):
        if i not in piv:
            v = list(unit(n, i))
            for j in sorted(piv, reverse=True):
                v[j] = dot(piv[j], v)
            basis.append(tuple(v))
    return basis


def lin(cols, x):
    return tuple(dot(row, x) for row in zip(*cols, strict=True))


def quad_samples(basis):
    # For equality of homogeneous quadratics it suffices to compare on
    # a basis and on all pairwise sums.
    return basis + [add(x, y) for x, y in combinations(basis, 2)]


def tensor(x, y):
    return tuple(T[a][b] for a in x for b in y)


class Graph:
    def __init__(self, base, data):
        check_cubics(base, data)
        self.n = n = base.n
        self.m = m = n - 2
        self.e = [unit(m, i) for i in range(m)]
        self.j = base.K
        self.j2 = list(map(square, base.K))
        self.pairs = list(zip(base.pairs, data[:len(base.pairs)], strict=True))
        self.M = [tuple(data[len(base.pairs)+m*i:len(base.pairs)+m*(i+1)])
                  for i in range(n)]
        restrict = lambda r: tuple(dot(r, x) for x in self.j)
        A, B, Z, Q = base.forms
        z, q = self.z, self.q = restrict(Z), restrict(Q)
        r = [restrict(square(A)), restrict(square(B))]
        if any(q):
            r.append(restrict(add(square(Q), Q)))
        W = [z]+r+self.M
        self.P = kernel(W, m)
        self.u = u = rank(W)-1
        self.s = s = max(0, u+1-len(r))
        self.general = rank([z]+r) == len(r)+1 if s else rank(r) == u+1
        # The last m entries of the columns of both j and j2 form I_m.
        for x in self.P:
            assert lin(self.j, x) == lin(self.j2, x)
            assert dot(q, x) == dot(square(q), x)
        self.graph = [x+x+(0,) for x in kernel(r, m)]
        self.G = kernel([q+square(q)+(0,)], 2*m+1)
        for v in quad_samples(self.graph):
            x = v[:m]
            assert lin(self.j, x) == lin(self.j2, x)
            assert not dot(q+square(q)+(0,), v)
            assert not self.Q(v)
        polar = [[self.B(x, y) for y in self.G] for x in self.G]
        self.polar_rank = rank(polar)
        self.rad = [lin(self.G, v) for v in kernel(polar, len(self.G))]
        self.split = s > 0 and self.polar_rank == 2*s and not any(map(self.Q, self.rad))
        for x in self.P:
            assert not any(self.B(x+x+(0,), y) for y in self.G)
        if self.general:
            assert len(self.graph) == len(self.P)+s
            assert rank([[self.B(x, y) for y in self.G] for x in self.graph]) == s
            if s:
                assert any(dot(z, v[:m]) for v in self.graph)
                # Tangent dimension count of note 131. Test with actual M rows.
                I = [unit(n, i) for i in range(n)]
                directions = [tensor(i, w) for i in I for w in [z]+r]
                for i, j in combinations(range(n), 2):
                    directions.append(add(tensor(I[i], self.M[j]), tensor(I[j], self.M[i])))
                assert rank(directions) == n*(u+1)-s*(s-1)//2

    def p(self, x, twisted=False):
        return total(T[sq[c] if twisted else c][T[x[i]][x[j]]]
                     for (i, j), c in self.pairs)

    def p0(self, x):
        return self.p(lin(self.j, x))

    def t0(self, x):
        w = lin(self.j, x)
        return dot(lin(self.M, w), x) ^ self.p(w, True)

    def C(self, y, x):
        v, w = lin(self.j2, y), lin(self.j, x)
        pol = self.p(add(v, w), True) ^ self.p(v, True) ^ self.p(w, True)
        return dot(lin(self.M, v), x) ^ pol

    def Q(self, v):
        x, y, t = v[:self.m], v[self.m:-1], v[-1]
        return (self.t0(x) ^ self.C(y, x) ^ self.p(lin(self.j2, y), True)
                ^ sq[t] ^ T[t][dot(self.z, x)])

    def B(self, v, w):
        return self.Q(add(v, w)) ^ self.Q(v) ^ self.Q(w)


def compare(g, other, a, b, h):
    # The two coordinate systems on K have already been aligned.
    m = g.m
    assert (g.z, g.q, g.u, g.s, g.polar_rank, g.split) == (
        other.z, other.q, other.u, other.s, other.polar_rank, other.split)
    assert rank(g.P+other.P) == len(g.P) == len(other.P)
    for x in quad_samples(g.e):
        assert g.p0(x) ^ other.p0(x) == dot(a, square(x)) ^ T[dot(g.q, x)][dot(b, x)]
        assert g.t0(x) ^ other.t0(x) == (
            sq[dot(b, x)] ^ T[dot(g.z, x)][dot(b, x)] ^ T[dot(g.q, x)][dot(h, x)])
    for y, x in product(g.e, repeat=2):
        assert g.C(y, x) ^ other.C(y, x) == (
            T[dot(a, y)][dot(g.z, x)] ^ T[dot(square(b), y)][dot(g.q, x)]
            ^ T[dot(square(g.q), y)][dot(h, x)])

    def shift(v):
        return v[:-1]+(v[-1] ^ dot(a, v[m:-1]) ^ dot(b, v[:m]),)

    for v in quad_samples(g.G):
        assert other.Q(shift(v)) == g.Q(v)
    if g.general and other.general and g.split:
        return rank([[other.B(shift(x), y) for x in g.graph] for y in other.graph]) % 2
    return None



def check_switches():
    count = 0
    for D, data in samples():
        L = adapt(D, data)
        g = Graph(L.base, L.data)
        for t, rho in choices(L, 2):
            new = switched(L, t, rho)
            g2 = Graph(new.base, new.data)
            b = tuple(dot(rho, x) for x in g.j)
            a = scale(square(add(b, g.z)), t)
            h = tuple(dot(square(rho), x) for x in g.j)
            parity = compare(g, g2, a, b, h)
            assert parity in (None, 0) or not any(g.q)
            count += 1
    print("checked switch identities on", count, "switches")


def check_large():
    for n in (6, 7, 8):
        D, zero, second = oriented(n)
        g, other = Graph(D, zero), Graph(D, second)
        v = (0,)*g.m
        a = tuple(dot(D.forms[2], x) for x in g.j2)
        assert g.general and other.general and g.split
        assert g.u == 3 and g.s == 1 and g.polar_rank == 2
        assert compare(g, other, a, v, v) == 1
        assert compare(g, g, v, v, v) == 0
        # A family with nonzero contraction in note 131 and q=0.
        A, B, Z, _ = D.forms
        E = Data(A, B, Z, D.zero)
        w = [0]*len(E.pairs)+[T[sq[A[i]]][int(j==2)] ^ T[sq[B[i]]][int(j==3)]
                               for i, j in E.Midx]
        g0 = Graph(E, w)
        assert g0.general and g0.u == min(4, n-3)
        print("n", n, "opposite components checked, q=0 case (u,s,polar rank)",
              (g0.u, g0.s, g0.polar_rank))


if __name__ == "__main__":
    check_large()
    check_switches()

