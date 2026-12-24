"""Notes 120-121. Rank four tensor invariant and a family with a free scalar."""
from itertools import combinations
from global_four import Data, Lift, example, T, inv, sq, add, scale, dot, total, evaluate
from check_global_switch import square, check_cubics, adapt, choices, switched, compare
from check_global_four import check
from check_global_growth import invariant8


def solve(rows, rhs):
    a = [list(v)+[c] for v, c in zip(rows, rhs, strict=True)]
    p = []
    for j in range(len(rows[0])):
        r = len(p)
        k = next((t for t in range(r, len(a)) if a[t][j]), None)
        if k is None:
            continue
        a[k], a[r] = a[r], a[k]
        a[r] = scale(a[r], inv(a[r][j]))
        for t in range(len(a)):
            if t != r:
                a[t] = add(a[t], a[r], a[t][j])
        p.append(j)
    x = [0]*len(rows[0])
    for j, v in zip(p, a):
        x[j] = v[-1]
    assert all(dot(row, x) == c for row, c in zip(rows, rhs, strict=True))
    return tuple(x)


def dual(D):
    u = solve(D.forms, [0, 0, 1, 0])
    v = solve(D.forms, [0, 0, 0, 1])
    return u, v


def tensor(D, data, x, d):
    _, _, z, q = D.forms
    assert all(dot(t, x) == dot(t, d) == 0 for t in D.forms[:2])
    assert not dot(q, x)
    Q, O, O2, M = 0, 0, 0, 0
    for (i, j), c in zip(D.pairs, data):
        Q ^= T[c][T[x[i]][x[j]]]
        O ^= T[c][T[x[i]][d[j]] ^ T[x[j]][d[i]]]
        O2 ^= T[sq[c]][T[sq[x[i]]][d[j]] ^ T[sq[x[j]]][d[i]]]
    for (i, j), c in zip(D.Midx, data[len(D.pairs):], strict=True):
        M ^= T[c][T[sq[x[i]]][d[j]]]
    return sq[O] ^ T[dot(q, d)][M ^ O2 ^ T[Q][dot(z, d)]]


def scalar(D, data):
    return tensor(D, data, *dual(D))


def family(D, t):
    u, v = dual(D)
    rows = (square(u), u, add(square(v), v))
    f = solve(rows, (0, 1, 0))
    g = solve(rows, (1, 0, 0))
    z, q = D.forms[2:]
    data = [0]*len(D.pairs)
    for i, j in D.Midx:
        d = D.K[j-2]
        data.append(T[t][T[f[i]][dot(z, d)] ^ T[g[i]][dot(q, d)]])
    check_cubics(D, data)
    return data


def check_change(D, data, seed, x, d):
    coeff = [(j * 33 + seed * 17 + 27) % 256 for j in range(3*D.n)]
    moved = add(data, [total(evaluate(c, t) for c, t in zip(row, coeff, strict=True))
                       for row in D.changes()])
    check_cubics(D, moved)
    assert tensor(D, data, x, d) == tensor(D, moved, x, d)
    return moved


if __name__ == "__main__":
    D = example(4, 2)
    u, v = dual(D)
    assert u == (125, 13, 174, 63) and v == (104, 166, 107, 17)
    assert family(D, 1) == [0]*10+[66, 96, 118, 84, 175, 95, 0, 0]
    for i, j, l in combinations(D.V, 3):
        if i ^ j != l:
            d = D.d(i, j, l)
            assert all(dot(f, d) for f in D.forms[2:])
    for t in range(256):
        data = family(D, t)
        assert scalar(D, data) == t
        check_change(D, data, t, u, v)
    print("All 256 scalars, cubics and changes OK", flush=True)
    total_rows = pairs = 0
    for t in (0, 1, 2, 22, 93, 255):
        data = family(D, t)
        L = Lift(D, data)
        assert invariant8(L) == (2, (3, 4), (4, 4), (4, 4))
        total_rows += check(L)
        L = adapt(D, check_change(D, data, t+3, u, v))
        assert scalar(L.base, L.data) == t
        for a, rho in choices(L, 2):
            P = switched(L, a, rho)
            assert scalar(P.base, P.data) == t
            pairs += compare(L, P, a, rho)
    print("Jacobi triples", total_rows, "envelope pairs", pairs)
