#!/usr/bin/env python3
"""Notes 61-69. Construct d=4 tables and check them over F_1024."""
from functools import reduce
from itertools import combinations, combinations_with_replacement
from math import comb
from operator import xor
import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O")

# x^10 + x^3 + 1. Check that multiplication by x has order 1023.
def field():
    a = np.arange(1024, dtype=np.uint16)
    x = a.copy()
    m = np.zeros((1024, 1024), dtype=np.uint16)
    for k in range(10):
        m ^= x[:, None] * ((a >> k) & 1)[None, :]
        x = (x << 1) ^ ((x >> 9) * 1033)
    exp = [1]
    for _ in range(1022):
        exp.append(int(m[2, exp[-1]]))
    assert m[2, exp[-1]] == 1 and len(set(exp)) == 1023
    return m, exp


F, EXP = field()
M = F.tolist()
INV = (F == 1).argmax(axis=1).tolist()
assert all(M[i][INV[i]] == 1 for i in range(1, 1024))
# Elements of F_32 in a binary basis. Keep an additive subspace for n=4.
E = []
for i in range(32):
    v = [reduce(xor, (EXP[33*r] for r in range(5) if i >> r & 1), 0)]
    for _ in range(4):
        v.append(M[v[-1]][v[-1]])
    assert M[v[-1]][v[-1]] == v[0]
    E.append(v)
assert len({v[0] for v in E}) == 32 and 2 not in {v[0] for v in E}


def add(*polys):
    t = {}
    for p in polys:
        for i, v in p.items():
            t[i] = t.get(i, 0) ^ v
    return {i: v for i, v in t.items() if v}


def scale(a, p):
    return {i: M[a][x] for i, x in p.items() if a and x}


def wedge(p, q):
    return add(*({i | j: M[x][y]} for i, x in p.items() for j, y in q.items() if not i & j))


def contract(v, p):
    return add(*({i ^ (1 << j): M[x][z]} for i, x in p.items()
                 for j, z in enumerate(v) if z and i >> j & 1))


def evaluate(i, p):
    return contract(E[i], p).get(0, 0)


def relations(cols):
    # Return independent relations among sparse columns.
    pivots, out = {}, []
    for j, p in enumerate(cols):
        u = {j: 1}
        while p:
            k = min(p)
            a = p[k]
            if k not in pivots:
                pivots[k] = (scale(INV[a], p), scale(INV[a], u))
                break
            v, w = pivots[k]
            p, u = add(p, scale(a, v)), add(u, scale(a, w))
        else:
            out.append(u)
    return out


def coordinates(base):
    # Precompute a left inverse, then check every output in ambient space.
    pivots = {}
    for j, p in enumerate(base):
        u = {j: 1}
        while p:
            k = min(p)
            a = p[k]
            if k not in pivots:
                pivots[k] = (scale(INV[a], p), scale(INV[a], u))
                break
            v, w = pivots[k]
            p, u = add(p, scale(a, v)), add(u, scale(a, w))
    assert len(pivots) == 4

    def solve(p):
        u = {}
        while p:
            k = min(p)
            v, w = pivots[k]
            u, p = add(u, scale(p[k], w)), add(p, scale(p[k], v))
        return [u.get(j, 0) for j in range(4)]
    return solve


def model(n, h, twist, qrank):
    W = range(1, 1 << n)
    if h == 2:
        # Encode e,f by extra keys. Use successive extra Moore rows for Q.
        assert qrank in range(min(n-3, 2-int(twist))+1)
        B = {}
        for i in W:
            v = [{1 << r: 1, 1: M[E[i][r]][INV[E[i][0]]]} for r in range(1, 5)]
            B[i] = v[:2] + [add({32: 1}, v[2] if qrank else {}),
                            add({64: 1}, v[3] if qrank == 2 else {})]

        def bracket(i, p, j, q):
            u, v = (p.get(r, 0) for r in (32, 64))
            w, z = (q.get(r, 0) for r in (32, 64))
            area = M[u][z] ^ M[v][w]
            return add(scale(evaluate(j, p), q), scale(evaluate(i, q), p),
                       scale(area, contract(E[i], contract(E[j], {7: 1}))),
                       {64: M[u][w]} if twist else {})
    elif h == 3:
        # Take the whole joint kernel in Lambda(z0,...,z_{n-1}).
        g = {0: 1, 7: 1} if twist else {0: 1}
        B = {}
        for i in W:
            c = contract(E[i], {1: 1, 10: 1})
            cols = []
            for mask in range(1 << n):
                p = {mask: 1}
                col = contract(E[i], p)
                for r in range(3, n):
                    v = contract([int(s == r) for s in range(n)], p)
                    if r == 3:
                        v = add(v, wedge(c, p))
                    col.update({(r, key): x for key, x in v.items()})
                cols.append({(0, k) if isinstance(k, int) else k: x for k, x in col.items()})
            B[i] = relations(cols)
            assert len(B[i]) == 4

        def bracket(i, p, j, q):
            return contract(E[i ^ j], wedge(g, wedge(p, q)))
    else:
        assert n == 5 and h == 4 and not twist
        omega = {7: 1, 26: 2}
        B, reps = {}, {}
        for i in W:
            b = contract(E[i], omega)
            B[i] = []
            for r in range(1, 5):
                p = [int(s == r) for s in range(5)]
                x = contract(p, b)
                reps[id(x)] = p
                B[i].append(x)

        def bracket(i, p, j, q):
            v = {31: 1}
            for a in (E[i], E[j], reps[id(p)], reps[id(q)]):
                v = contract(a, v)
            return add(scale(evaluate(j, p), q), scale(evaluate(i, q), p),
                       scale(M[2][M[E[i][0]][E[j][0]]], v))

    C = {i: coordinates(B[i]) for i in W}
    T = np.zeros((1 << n, 1 << n, 4, 4, 4), dtype=np.uint16)
    L = np.zeros(T.shape[:3], dtype=np.uint16)
    for i in W:
        for j in W:
            L[i, j] = [evaluate(j, p) for p in B[i]]
            if i != j:
                for r, p in enumerate(B[i]):
                    for s, q in enumerate(B[j]):
                        T[i, j, r, s] = C[i ^ j](bracket(i, p, j, q))
    assert np.array_equal(T, T.transpose(1, 0, 3, 2, 4))
    return W, T, L


def mat(A, B):
    return np.bitwise_xor.reduce(F[A[..., :, :, None], B[..., None, :, :]], axis=-2)


def rank(X):
    X = X.copy()
    r = 0
    for j in range(X.shape[1]):
        p = np.flatnonzero(X[r:, j])
        if len(p):
            k = r + p[0]
            X[[r, k]] = X[[k, r]]
            X[r] = F[INV[X[r, j]], X[r]]
            rows = r + 1 + np.flatnonzero(X[r+1:, j])
            X[rows] ^= F[X[rows, j, None], X[r]]
            r += 1
        if r == len(X):
            break
    return r


def jacobi(W, T):
    def block(a, b, c):
        return np.bitwise_xor.reduce(F[T[a, b, :, :, :, None, None],
                                       T[a ^ b, c, None, None, :, :, :]], axis=2)
    for a, b, c in combinations_with_replacement(W, 3):
        v = (block(a, b, c) ^ block(b, c, a).transpose(2, 0, 1, 3)
             ^ block(c, a, b).transpose(1, 2, 0, 3))
        assert not v.any(), (a, b, c)


def square_growth(W, T):
    # Successive squared blocks span each step modulo inner derivations.
    # All initial blocks preserve weights, leaving only zero-weight matrices.
    blocks = []
    for i in W:
        D = mat(T[i], T[i, np.arange(len(W)+1) ^ i])
        blocks.extend(D.transpose(1, 0, 2, 3))
    B = np.array(blocks)
    stack, dims = [], []
    while True:
        stack.append(B.reshape(len(B), -1))
        d = rank(np.vstack(stack))
        if dims and dims[-1] == d:
            return tuple(dims)
        dims.append(d)
        B = mat(B, B)


def check_squares(W, T, L):
    I = np.eye(4, dtype=T.dtype)
    nil = []
    for i in W:
        D = mat(T[i], T[i, np.arange(len(W)+1) ^ i])
        D ^= F[L[i], L[i]][..., None, None] * I
        assert not mat(D, D).any()
        nil.extend(D.transpose(1, 0, 2, 3).reshape(4, -1))
    return rank(np.array(nil))


def socles(W, T, L, h):
    # Recover the lines as annihilators of the other radical.
    for i in W:
        lines = []
        for j in W:
            if i == j:
                continue
            ker = relations([{0: int(x)} if x else {} for x in L[j, i]])
            assert len(ker) == 3
            Y = np.array([[v.get(a, 0) for a in range(4)] for v in ker], dtype=T.dtype)
            A = mat(Y, T[i, j]).reshape(4, -1)
            line = relations([{k: int(x) for k, x in enumerate(row) if x} for row in A])
            assert len(line) == 1
            X = np.array([[line[0].get(a, 0) for a in range(4)]], dtype=T.dtype)
            assert rank(mat(X, T[i, j].reshape(4, -1)).reshape(4, 4)) == 1
            lines.append(X[0])
        assert rank(np.array(lines)) == h
    # Rank 4 in note 39, even when the third index is in another section.
    for i, j in combinations(W, 2):
        k = [a for a in W if a not in (i, j, i ^ j)]
        R = mat(L[i ^ j, k], T[i, j].reshape(16, 4).T)
        assert all(rank(B) == 4 for B in R.reshape(-1, 4, 4))


def inverse(A):
    B = np.hstack((A, np.eye(4, dtype=A.dtype)))
    for i in range(4):
        k = i + np.flatnonzero(B[i:, i])[0]
        B[[k, i]] = B[[i, k]]
        B[i] = F[INV[B[i, i]], B[i]]
        p = B[:, i].copy()
        p[i] = 0
        B ^= F[p[:, None], B[i]]
    assert np.array_equal(mat(A, B[:, 4:]), np.eye(4))
    return B[:, 4:]


def derivations(W, T, L, n):
    # Row convention. Recover D_{a+b} from an invertible ad(x_a) on X_b.
    m = 16 * n
    D = {1 << s: np.eye(m, dtype=T.dtype)[16*s:16*s+16].reshape(4, 4, m)
         for s in range(n)}

    def rhs(a, b):
        # Coefficients of [D_a x,y]+[x,D_b y] in the m unknowns.
        U = T[a, b]
        R = mat(U.transpose(1, 2, 0), D[a][:, None, :, :])
        S = mat(U.transpose(0, 2, 1)[:, None, :, :], D[b])
        return R ^ S

    for c in W:
        if c in D:
            continue
        a = c & -c
        b = a ^ c
        u = np.flatnonzero(L[a, b])[0]
        D[c] = mat(inverse(T[a, b, u]), rhs(a, b)[u].reshape(4, -1)).reshape(4, 4, m)
    # Impose every ordered basis pair on distinct weights, up to symmetry.
    equations = []
    for a, b in combinations(W, 2):
        left = mat(T[a, b].reshape(16, 4), D[a ^ b].reshape(4, -1))
        equations.append((left.reshape(4, 4, 4, m) ^ rhs(a, b)).reshape(-1, m))
    return m - rank(np.vstack(equations))


def check(n, h, twist, qrank=None):
    W, T, L = model(n, h, twist, qrank)
    jacobi(W, T)
    nil = check_squares(W, T, L)
    assert nil == (3 + int(h == 2 and qrank == 1)) * int(twist), nil
    socles(W, T, L, h)
    growth = square_growth(W, T)
    if h == 2:
        expected_growth = tuple(range(3 + qrank + nil, n + nil + 1))
    elif h == 4:
        expected_growth = (5,)
    elif not twist:
        expected_growth = tuple(range(4, n + 1))
    else:
        expected_growth = (6, n + 3)
    assert growth == expected_growth, growth
    d0 = derivations(W, T, L, n)
    expected = {2: (9, 4, 0), 3: (7,), 4: (5,)}
    assert d0 == n + (4 if twist else expected[h][qrank or 0])
    d = 4 * len(W)
    print(f"n={n} h={h} Qrank={qrank} twist={int(twist)} Jacobi={comb(d, 3)} squares={d*d} "
          f"flags={len(W)*(len(W)-1)//2} dim E={d+n+nil} dim Der={d+d0} growth={growth}", flush=True)
    return d0


if __name__ == '__main__':
    for n in (4, 5):
        for twist in (False, True):
            for qrank in range(min(n - 3, 2 - int(twist)) + 1):
                check(n, 2, twist, qrank)
            check(n, 3, twist)
    check(5, 4, False)
