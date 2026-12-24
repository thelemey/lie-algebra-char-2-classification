"""Switches in the four-dimensional weight spaces. Direct comparison in the old envelope."""
from itertools import combinations
from global_four import Data, Lift, example, T, inv, sq, at, dot, total, add, scale, evaluate


def square(v):
    return tuple(sq[x] for x in v)


def check_cubics(D, data):
    for row in D.equations():
        assert not total(evaluate(c, x) for c, x in zip(row, data, strict=True))


def adapt(D, data):
    # Centre i=1, first toral coordinate. C(i)=1 and B(i)=z(i)=q(i)=0.
    h, k, z, q = D.forms
    B = D.h[1]
    C = scale(h, inv(h[0])) if h[0] else scale(k, inv(k[0]))
    z, q = add(z, C, z[0]), add(q, C, q[0])
    A = Data(B, C, z, q)
    lin = (data[0],) + tuple(data[j] ^ z[j] ^ T[data[0]][C[j]] for j in range(1, D.n))
    coeff = [x for a in lin for x in (0, a, 0)]
    v = [v ^ total(evaluate(c, x) for c, x in zip(row, coeff, strict=True))
         for v, row in zip(data, A.changes(), strict=True)]
    assert tuple(v[:D.n]) == z
    check_cubics(A, v)
    return Lift(A, v)


def switched(L, a, rho):
    B, C, z, q = L.base.forms
    R = add(C, q)
    Cp = add(C, add(z, rho), a)
    D = Data(B, Cp, z, q)
    shift = [T[R[j]][rho[k]] ^ (T[R[k]][rho[j]] if j != k else 0)
             for j, k in D.pairs]
    shift += [T[sq[rho[j]]][dot(add(square(R), R), d)] for j, k in D.Midx
              for d in (L.base.K[k-2],)]
    v = add(L.data, shift)
    check_cubics(D, v)
    return Lift(D, v)


def choices(L, count):
    B, C, z, q = L.base.forms
    Q = add(square(z), L.R[1])
    roots = {sq[r] ^ r: r for r in range(256)}
    roots[0] = 0
    assert not Q[0]
    for a in range(1, 256):
        target = scale(Q, sq[a])
        if not all(x in roots for x in target):
            continue
        pi = tuple(roots[x] for x in target)
        if any(at(pi, j) == 1 for j in L.base.V):
            continue
        rho = scale(pi, inv(a))
        Cp = add(C, add(z, rho), a)
        if any(T[at(B, j)][at(Cp, k)] == T[at(B, k)][at(Cp, j)]
               for j, k in combinations(L.base.V, 2)):
            continue
        yield a, rho
        count -= 1
        if not count:
            return
    assert False, "too few switches"


def put(out, key, v):
    if v:
        t = out.get(key, 0) ^ v
        if t:
            out[key] = t
        else:
            out.pop(key, None)


def bracket(L, X, Y):
    out = {}
    for x, u in X.items():
        for y, v in Y.items():
            w = T[u][v]
            if x[0] and y[0]:
                for t, c in L.table[x, y]:
                    put(out, (x[0]^y[0], t), T[w][c])
            elif x[0] & (1 << y[1]) and not y[0]:
                put(out, x, w)
            elif y[0] & (1 << x[1]) and not x[0]:
                put(out, y, w)
    return out


def compare(L, P, a, rho):
    D = L.base
    pi = scale(rho, a)
    x = {(1, 3): a}
    images = {}
    for t in D.I:
        h = {(0, t): 1}
        if not t:
            h.update(x)
            h.update({(0, j): c for j, c in enumerate(pi) if c})
        images[0, t] = h
    def transport(j, row, m):
        y = {(j, u): c for u, c in enumerate(row) if c}
        for k, c in bracket(L, x, y).items():
            put(y, k, T[c][inv(m)])
        return y

    Q = {j: add(square(D.z[j]), L.R[j]) for j in D.V}
    for j in D.V:
        v = at(pi, j)
        m = 1 ^ v
        if j == 1:
            block = [(1, a, 0, 0), (0, 1, 0, 0), (0, 0, 1, a), (0, 0, 0, 1)]
        else:
            b = D.beta(1, j)
            block = [(m, 0, T[a][b], 0), (0, m, T[v][b], T[a][b]),
                     (0, 0, 1, 0), (0, 0, 0, 1)]
            # Intermediate brackets before the new normalization, note 114.
            e0 = transport(j, (1, 0, 0, 0), m)
            s0 = transport(j, (0, 1, 0, 0), m)
            u0 = transport(j, (0, 0, 0, 1), m)
            coeff = sq[T[T[a][b]][inv(m)]]
            for X, Y, c in [(e0, s0, coeff), (s0, u0, T[T[v][b]][inv(m)])]:
                g = scale(D.z[j], c)
                assert bracket(L, X, Y) == {(0, k): t for k, t in enumerate(g) if t}
            # The identity used for the square of the s-vector.
            rhs = add(add(Q[1], square(D.z[j])), D.h[1], T[at(Q[1], j)][inv(b)])
            assert add(Q[j], Q[j ^ 1]) == rhs
        for t, row in enumerate(block):
            images[j, t] = transport(j, row, m)
    count = 0
    for b, c in combinations(images, 2):
        got = bracket(L, images[b], images[c])
        expected = {}
        z = b[0]^c[0]
        if b[0]:
            for t, u in P.table[b, c]:
                for k, v in images[z, t].items():
                    put(expected, k, T[u][v])
        elif c[0] & (1 << b[1]):
            expected = images[c]
        assert got == expected, (b, c, got, expected)
        count += 1
    return count


def samples():
    for n in (4, 5):
        for mode in range(3):
            D = example(n, mode)
            pars = D.parameters()
            first, second, _ = pars
            for tag in (0, 1):
                vals = [0]*len(second) + [tag * (15+j) for j in range(D.size-len(first)-len(second))]
                yield D, D.representative(pars, vals)
    from global_four import root
    h = (1, 2, 4, 8, 16)
    D = Data(h, square(h), tuple(root[x] for x in h), (9, 171, 113, 162, 109))
    pars = D.parameters()
    for bit in (0, 143):
        yield D, D.representative(pars, [0]*9+[bit]+[0]*5)


if __name__ == "__main__":
    pairs = count = 0
    for D, data in samples():
        L = adapt(D, data)
        for a, rho in choices(L, 2):
            P = switched(L, a, rho)
            pairs += compare(L, P, a, rho)
            count += 1
    print("switches", count, "envelope pairs", pairs)
