"""Tests for the ordinary classes of notes 122-125 in the rank-four branch."""
from itertools import combinations
from global_four import Data, Lift, example, T, inv, sq, root, add, scale, dot, total, evaluate
from check_global_switch import square, check_cubics, adapt, choices, switched, compare
from check_global_four import check
from check_global_growth import invariant8, basis8
from check_scalar63 import family, scalar, solve, dual, tensor


def mval(D, data, x, y):
    return total(T[c][T[x[i]][y[j]]] for (i, j), c in zip(
        D.Midx, data[len(D.pairs):], strict=True))


def invariants_I(D, data, u, v):
    assert not any(D.forms[3]) and dot(D.forms[2], u) == 1 and not dot(D.forms[2], v)
    assert all(not dot(w, t) for w in D.forms[:2] for t in (u, v))
    om = om2 = pv = 0
    for (i, j), c in zip(D.pairs, data):
        b = T[u[i]][v[j]] ^ T[v[i]][u[j]]
        om ^= T[c][b]
        om2 ^= T[sq[c]][b]
        pv ^= T[sq[c]][T[v[i]][v[j]]]
    m = mval(D, data, v, u) ^ mval(D, data, u, v)
    return om, m ^ om2 ^ root[mval(D, data, v, v) ^ pv]


def regular(mode):
    # A and B have independent squares modulo H0. The fourth covector w
    # will serve as q for type III and as a complementary coordinate otherwise.
    h = (1, 2, 4, 8)
    k = (1, 4, 16, 64)
    z = (1, 16, 29, 205)
    w = (0, 13, 81, 66)
    B = add(k, w)
    assert len(basis8([h, B, square(h), square(B)])) == 4
    return Data(h, B, z, [(0,)*4, z, w][mode])


def first(a, b):
    D = regular(0)
    u, v = dual(regular(2))
    w = regular(2).forms[3]
    z = D.forms[2]
    p = [(T[a][T[z[i]][w[j]] ^ (T[z[j]][w[i]] if i != j else 0)]) for i, j in D.pairs]
    left = [r[len(p):] for r in D.equations()]
    rhs = [total(evaluate(c, x) for c, x in zip(r, p)) for r in D.equations()]
    M = solve([[op[0] if op else 0 for op in r] for r in left], rhs)
    data = p+list(M)
    delta = invariants_I(D, data, u, v)[1] ^ b
    c = next(square(f) for f in D.forms[:2] if dot(square(f), v))
    c = scale(c, T[delta][inv(dot(c, v))])
    extra = [T[c[i]][dot(z, D.K[j-2])] for i, j in D.Midx]
    data = p+list(add(M, extra))
    assert invariants_I(D, data, u, v) == (a, b)
    check_cubics(D, data)
    return D, data, u, v


def second(t):
    D = example(4, 1)
    w = example(4, 2).forms[3]
    u, v = dual(example(4, 2))[::-1]
    f, g = (44, 169, 166, 0), (68, 3, 97, 0)
    data = [0]*10 + [T[t][T[f[i]][dot(w, D.K[j-2])] ^ T[g[i]][dot(D.forms[3], D.K[j-2])]]
                     for i, j in D.Midx]
    assert tensor(D, data, u, v) == t
    return D, data, u, v


def models(values):
    u, v = dual(example(4, 2))
    yield 'I special', (example(4, 0), [0]*18, u, v)
    for a in range(2):
        for b in range(2):
            yield f'I {a} {b}', first(a, b)
    for t in (0, 1):
        yield f'II {t}', second(t)
    h, k, z, _ = example(4, 0).forms
    e = tuple(root[x] for x in v)
    q = solve([e, v], (1, 1))
    D = Data(h, k, z, q)
    yield 'III special', (D, [0]*18, *dual(D))
    D = example(4, 2)
    for t in values:
        yield f'III family {t}', (D, family(D, t), u, v)


def change(D, data, c):
    v = [total(evaluate(t, x) for t, x in zip(row, c, strict=True))
         for row in D.changes()]
    return add(data, v)


def same_embedding(L):
    """Solve (1)-(2) of note 122 at F=0 over the indicated subfield.
    At most one centre is used; skip when its equations need a field extension.
    """
    D = L.base
    B, C, z, q = D.forms
    R = add(C, q)
    restriction = lambda f: tuple(dot(f, d) for d in D.K)
    m = restriction(L.R[1])
    u = restriction(z)
    v = restriction(add(square(R), R))
    w = restriction(square(B))
    terms = {scale(w, sq[c]): c for c in range(256)}
    for a in range(1, 256):
        if any(total(T[a][z[j]] for j in D.I if i & (1 << j)) == 1 for i in D.V):
            continue
        for b in range(256):
            c = terms.get(add(add(m, u, inv(a) ^ b), v, sq[b]))
            if c is None:
                continue
            s = add(scale(B, c), R, b)
            col = [c, b, b]+[t for j in range(1, 4) for t in (0, s[j], 0)]
            data = change(D, L.data, col)
            check_cubics(D, data)
            assert tuple(data[:4]) == z
            A = Lift(D, data)
            assert restriction(A.R[1]) == scale(u, inv(a))
            P = switched(A, a, z)
            assert P.base.forms == D.forms
            for algebra in (A, P):
                # The remaining freedom is an arbitrary multiple of B.
                r = scale(z, inv(a))
                assert len(basis8([B, add(r, algebra.R[1])])) == 1
                algebra.R[1] = r
                algebra.build()
            return compare(A, P, a, z)
    return 0


def value(D, data, u, v, mode):
    if mode == 'I':
        return invariants_I(D, data, u, v)
    if mode == 'II':
        return tensor(D, data, u, v)
    assert (u, v) == dual(D)
    return scalar(D, data)


def tests():
    signatures = set()
    rows = pairs = loops = 0
    for name, (D, data, u, v) in models((0, 1, 2, 22)):
        mode = name.split()[0]
        for i, j, l in combinations(D.V, 3):
            if l == i ^ j:
                continue
            d = D.d(i, j, l)
            assert dot(D.forms[2], d)
            assert bool(dot(D.forms[3], d)) == (mode != 'I')
        check_cubics(D, data)
        A = Lift(D, data)
        rows += check(A)
        profile = invariant8(A)
        # Read dim U directly via note 117: W0 occurs after P reaches T.
        index = 1+profile.index((4, 4))
        special = profile[index][0] == 3
        assert special == ('special' in name)
        x = value(D, data, u, v, mode)
        sig = (mode, special, x)
        assert sig not in signatures
        signatures.add(sig)
        changed = change(D, data, [(j*7+27) % 256 for j in range(12)])
        L = adapt(D, changed)
        assert value(L.base, L.data, u, v, mode) == x
        for a, rho in choices(L, 2):
            P = switched(L, a, rho)
            F = scale(add(L.base.forms[2], rho), a)
            J = lambda x: add(x, (1, 0, 0, 0), dot(F, x))
            assert value(P.base, P.data, J(u), J(v), mode) == x
            pairs += compare(L, P, a, rho)
        loops += same_embedding(L)
        print(name, x, flush=True)
    assert loops == 12*2016
    print(len(signatures), "signatures", rows, "Jacobi triples", pairs, "pairs", loops, "loop pairs")


if __name__ == "__main__":
    tests()
