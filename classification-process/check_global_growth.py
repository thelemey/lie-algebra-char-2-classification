"""Growth flags of the global lifts. Exact tests over two finite fields."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from global_four import T, sq, inv, at, add, scale, dot, compose, plus as op_add, diagonal
from check_global_switch import adapt, choices, samples, square, switched


def basis8(rows):
    pivots = {}
    for row in rows:
        for i in range(len(row)):
            a = row[i]
            if not a:
                continue
            if i not in pivots:
                pivots[i] = scale(row, inv(a))
                break
            row = add(row, pivots[i], a)
    return list(pivots.values())


def invariant8(L):
    D = L.base
    h, k, z, q = D.forms
    H = [h, k, z]
    ranks = lambda u: len(basis8(u))
    mode = ranks([h, k, q])-2 + ranks(H+[q])-3
    # Compute M using the coefficients on K. Independently use actual
    # squared lower basis vectors to check the row space modulo H+H0^[2].
    M = [[0]*D.n for _ in D.I]
    for (i, j), c in zip(D.Midx, L.data[len(D.pairs):], strict=True):
        M[i][j] = c
    A = H+[square(h), square(k), add(square(q), q)]
    W = basis8(A+M)
    Q = [add(square(D.z[j]), L.R[j]) for j in D.V]
    W2 = A+[add(v, square(z)) for v in Q]
    assert ranks(W2) == ranks(W+W2) == len(W)
    out = [mode]
    for seed in (H, W):
        X = basis8(seed)
        while True:
            out.append((len(X), ranks(X+[q])))
            if len(X) == D.n:
                break
            Y = basis8(X+[square(t) for t in X]+Q+[add(square(q), q)])
            assert len(Y) > len(X)
            X = Y
    return tuple(out)


# Independent construction in F_2[t]/(t^16+t^12+t^3+t+1).
MOD = 0x1100B


@lru_cache(maxsize=130000)
def mul(x, y):
    w = 0
    while y:
        if y & 1:
            w ^= x
        x = (x << 1) ^ (MOD if x & 32768 else 0)
        y >>= 1
    return w


def power(x, n):
    t = 1
    while n:
        if n & 1:
            t = mul(t, x)
        x = mul(x, x)
        n >>= 1
    return t


def plus(x, y):
    return tuple(a ^ b for a, b in zip(x, y, strict=True))


def F(x):
    return tuple(mul(a, a) for a in x)


def basis(rows):
    pivots = {}
    for row in rows:
        for i in range(len(row)):
            a = row[i]
            if not a:
                continue
            if i not in pivots:
                t = power(a, 65534)
                assert mul(t, a) == 1
                pivots[i] = tuple(mul(t, x) for x in row)
                break
            row = plus(row, tuple(mul(a, x) for x in pivots[i]))
    return list(pivots.values())


def good(h, k, z, q):
    # Check every binary pair, and every triple via the normalized
    # contraction d. The example may have q=0.
    V = range(1, 1 << len(h))
    u, v, w, r = [[at(f, i) for i in [0, *V]] for f in (h, k, z, q)]
    beta = [[mul(x, b) ^ mul(y, a) for a, b in zip(u, v)] for x, y in zip(u, v)]
    for i, j in combinations(V, 2):
        if not beta[i][j]:
            return False
    for i, j, l in combinations(V, 3):
        if l == i ^ j:
            continue
        for f in ([w, r] if any(q) and q != z else [w]):
            if not (mul(beta[i][j], f[l]) ^ mul(beta[j][l], f[i]) ^ mul(beta[l][i], f[j])):
                return False
    return True


def growth(h, k, z, q):
    n = len(h)
    H = [h, k, z]
    mode = len(basis([h, k, q]))+len(basis(H+[q]))-5
    U = H + [F(h), F(k), plus(q, F(q))]
    out = []
    for seed in (H, U):
        X = basis(seed)
        sizes = []
        for t in range(n):
            sizes.append((len(X), len(basis(X+[q]))))
            X = basis(X+[F(x) for x in X]+[plus(q, F(q))])
        assert len(X) == n
        out.append(tuple(sizes))
    return mode, *out


def parts(n, k):
    return (p for p in combinations_with_replacement(range(1, n+1), k) if sum(p) == n)


def designs(n):
    for p in parts(n, 3):
        for c in sorted(set(p)):
            yield (0, p, c), p, p.index(c), None
        yield (1, p), p, 2, None
    for p in parts(n, 4):
        for c in sorted(set(p)):
            for length in sorted(set(p)):
                for extra in range(1+int(c == length and p.count(c) > 1)):
                    # Extra design means q enters one step earlier in U.
                    for b in sorted(set(permutations(p))):
                        if b[-1] != max(b):
                            continue
                        spec = [(s, cut) for s in (1, 2, 3) if b[s] == c
                                for cut in range(4) if b[cut] == length
                                and (c != length or p.count(c) < 2 or (cut != s) == bool(extra))
                                and (c != length or c != max(b) or p.count(c) < 2 or (s == 3 and cut == 3 if not extra else cut != 3))]
                        if spec:
                            zpos, cut = spec[0]
                            yield (2, p, c, length, extra), b, zpos, cut
                            break
                    else:
                        raise AssertionError((p, c, length, extra))


def test_design(n, key, b, zpos, cut):
    from random import Random
    rng = Random(31)
    for trial in range(100):
        y = [tuple(rng.randrange(1, 65536) for _ in range(n))]
        for t in range(1, n):
            y.append(F(y[-1]))
        if len(basis(y)) < n:
            continue
        vals = [y[sum(b[:i])] for i in range(len(b))]
        if cut is not None:
            vals = [plus(v, y[0]) if 0 < i <= cut else v for i, v in enumerate(vals)]
        z = vals[zpos]
        h, k = [v for i, v in enumerate(vals) if i != zpos and (cut is None or i)]
        q = [tuple([0]*n), z, vals[0]][key[0]]
        if not good(h, k, z, q):
            continue
        mode, X, U = result = growth(h, k, z, q)
        assert mode == key[0]
        if mode == 2:
            assert next(t for t, (a, v) in enumerate(X) if a == v) == key[3]
            if key[2] == key[3] and b.count(key[2]) > 1:
                assert next(t for t, (a, v) in enumerate(U) if a == v) == key[3]-key[4]
        for s in range(n):
            assert X[s][1] == sum(min(t, s+1) for t in b), (key, b, s, X)
            assert U[s][1] == sum(min(t, s+1+(i != zpos or mode == 1)) for i, t in enumerate(b))
        return result
    raise AssertionError(key)


def certificate(D):
    # The full fibre of note 111 over the algebraic closure, not just
    # a search over the rational points of a finite field.
    a, b, X = D.parameters()
    assert (
        len(a) == 15 and all(len(c) == 1 for c in b[:9]) and b[9:] == [(121, 165)])
    h, k, z, q = D.forms
    P = [h, k, z, square(h), square(k), square(z), add(square(q), q)]
    r = (169, 107, 233, 147, 1)
    y = (207, 27, 123, 1, 0)
    assert len(basis8(P)) == 4 and all(dot(row, r) == 0 for row in P)
    A = [[() for _ in range(6)] for i in D.I]
    for j, (i, t) in enumerate(D.Midx, start=len(D.pairs)):
        for f, op in enumerate(X[j][9:]):
            A[i][f] = op_add(A[i][f], compose((r[t],), op))
    v = []
    for col in zip(*A):
        op = ()
        for u, c in zip(y, col):
            op = op_add(op, compose((u,), c))
        v.append(op)
    assert v == [(120, 183)]+[()]*5
    assert T[120][143] ^ T[183][sq[143]] == 23
    free = diagonal([row[1:] for row in A])
    assert len(free) == 3 and all(len(c) == 1 for c in free)
    print("rank five, linear certificate", v[0], "value 23, rank of free restriction 3")


if __name__ == "__main__":
    assert power(2, 65535) == 1 and all(power(2, 65535//d) != 1 for d in (3, 5, 17, 257))
    for j, (D, data) in enumerate(samples()):
        L = adapt(D, data)
        x = invariant8(L)
        for a, rho in choices(L, 2):
            assert invariant8(switched(L, a, rho)) == x
        print("sample", j, x)
    certificate(D)
    for n in range(4, 7):
        found = {}
        for key, b, zpos, cut in designs(n):
            result = test_design(n, key, b, zpos, cut)
            assert result not in found, (key, found.get(result))
            found[result] = key
        print("rank", n, "distinct", len(found), [sum(t[0] == m for t in found) for m in range(3)])
