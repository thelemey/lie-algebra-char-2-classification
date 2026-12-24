#!/usr/bin/env python3
"""Notes 73-76. Exact reconstruction of the outer bracket from a single square."""
from itertools import chain, product
from functools import reduce
from operator import xor
import numpy as np
import check_sixteen as sixteen

if not __debug__:
    raise RuntimeError("Run without -O")


def mul(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a >= 32:
            a ^= 37
    return c


F = np.array([[mul(i, j) for j in range(32)] for i in range(32)], dtype=np.uint8)
INV = (F == 1).argmax(axis=1)
assert all(F[a, INV[a]] == 1 for a in range(1, 32))


def mat(a, b):
    return np.bitwise_xor.reduce(F[a[..., :, :, None], b[..., None, :, :]], axis=-2)


def rank(a):
    a = a.copy()
    p = 0
    for j in range(a.shape[1]):
        k = np.flatnonzero(a[p:, j])
        if len(k):
            a[[p, p+k[0]]] = a[[p+k[0], p]]
            a[p] = F[a[p], INV[a[p, j]]]
            a[p+1:] ^= F[a[p+1:, j, None], a[p]]
            p += 1
            if p == len(a):
                break
    return p


def inv(a):
    n = len(a)
    eye = np.eye(n, dtype=np.uint8)
    b = np.hstack([a, eye])
    for j in range(n):
        k = np.flatnonzero(b[j:, j])
        if not len(k):
            raise ValueError("singular")
        b[[j, j+k[0]]] = b[[j+k[0], j]]
        b[j] = F[INV[b[j, j]], b[j]]
        v = b[:, j].copy()
        v[j] = 0
        b ^= F[v[:, None], b[j]]
    b = b[:, n:]
    assert np.array_equal(mat(b, a), eye)
    return b


def combine(x, basis):
    return mat(x.reshape(-1,len(basis)), basis.reshape(len(basis), -1)).reshape(*x.shape[:-1], *basis.shape[1:])


def wt(v, d):
    return np.array([v >> i & 1 for i in range(d)], dtype=np.uint8)


def witt(n):
    # [h_i,y_j] = h(j)y + y(i)h. P comprises labels below 2^(n-1).
    d, m = n, 1 << (n-1)
    eye = np.eye(d, dtype=np.uint8)

    def act(i, j):
        return (wt(j, d)[:, None, None] * eye) ^ (eye[:, :, None] * wt(i, d))

    A = np.array([[act(i, m ^ j) for i in range(m)] for j in range(m)]).transpose(1, 2, 0, 3, 4)
    B = np.array([[act(i ^ m, j ^ m).transpose(0, 2, 1)
                   for j in range(m)] for i in range(m)])
    return A, B, np.array([1 << i for i in range(d)], dtype=np.uint8)


def model16():
    # Coordinates of internal weight 0 are H1,H2. Outer positions are u+p.
    table = sixteen.table()
    vals = (2, 4, 0, 0)
    def ev(poly):
        return reduce(xor, (reduce(mul, (v for r, v in enumerate(vals)
                         for _ in range((mon >> (5*r)) & 31)), 1) for mon in poly), 0)

    M = [[6, 7], [0, 1], [2, 3], [4, 5]]
    W = [[8+i, 8+(7 ^ i)] for i in range(4)]

    def get(x, y, tgt):
        assert all(not ev(v) or k in tgt for k, v in table[x][y].items())
        return [ev(table[x][y].get(k, ())) for k in tgt]

    A = np.array([[[[get(x, y, W[p ^ i]) for y in W[p]] for p in range(4)]
                   for x in M[i]] for i in range(4)], dtype=np.uint8).swapaxes(-1, -2)
    B = np.array([[[[get(x, y, M[i ^ j]) for y in W[j]] for x in W[i]]
                  for j in range(4)] for i in range(4)], dtype=np.uint8)
    for t in range(32):
        e = np.array([1, t], dtype=np.uint8)
        if all(rank(combine(e, B[0, i])) == 2 and
               rank(mat(A[i, :, 0], e[:, None])[:, :, 0]) == 2 for i in range(1, 4)):
            return A, B, e
    raise AssertionError("no cyclic e")


def recover(A, e, q):
    # Only nonzero internal degrees in A are available to this routine.
    m, d = A.shape[:2]
    nz = range(1, m)
    positions = np.arange(m)
    basis = np.eye(d, dtype=np.uint8)
    # U[i,r] e = the r-th basis vector of W_{u+i}.
    U = {i: combine(inv(mat(A[i, :, 0], e[:, None])[..., 0]), A[i]) for i in nz}
    # Pick invertible operators in degrees 1,2. A generic linear combination
    # works. The iteration is deterministic and covers all projective points.
    S, SI = {}, {}
    for i in (1, 2):
        first = mat(combine(e, A[i])[0], e[:, None])[:, 0]
        for v in chain([first], product(range(32), repeat=d)):
            if not any(v) or (isinstance(v, tuple) and next(a for a in v if a) != 1):
                continue
            X = combine(np.array(v, dtype=np.uint8), U[i])
            if all(rank(b) == d for b in X):
                S[i], SI[i] = X, [inv(b) for b in X]
                break
        assert i in S

    def comm(i, X, j, Y):
        return mat(X[..., positions ^ j, :, :], Y) ^ mat(Y[..., positions ^ i, :, :], X)

    D = np.zeros((m, m, d, d, m, d, d), dtype=np.uint8)
    for i, j in product(nz, repeat=2):
        if i == j:
            continue
        alpha = comm(i, U[i][:, None], j, U[j])
        beta = combine(U[i][:, j].swapaxes(-1, -2), U[i ^ j])
        D[i, j] = F[q[j], alpha] ^ F[q[i ^ j], beta]

    for j in nz:
        i = 1 if j != 1 else 2
        # D(S_i x',y) = [S_i,D(x',y)] + D(x',S_i y).
        rhs = comm(i, S[i], i ^ j, D[i, j]) ^ combine(S[i][j].T, D[i, i ^ j].swapaxes(0, 1)).swapaxes(0, 1)
        D[0, j] = combine(SI[i][i].T, rhs)
        D[j, 0] = D[0, j].swapaxes(0, 1)

    for i in positions:
        for j in positions:
            if i == j:
                continue
            # D(x_i,y_i) z_j = D(y_i,z_j) x_i + D(x_i,z_j) y_i.
            block = D[i, j, :, :, i].transpose(3, 0, 2, 1)
            D[i, i, :, :, j] = block ^ block.swapaxes(0, 1)
        v = i ^ 1
        H = combine(S[1][i].T, D[v, i, :, :, i])
        rhs = H ^ H.swapaxes(0, 1) ^ mat(D[i, i, :, :, v], S[1][i])
        D[i, i, :, :, i] = mat(SI[1][i], rhs)
    return D


def check(name, data):
    A, B, e = data
    m, d = A.shape[:2]
    q = []
    for i in range(m):
        # Q restricted to the external position i, computed from the input.
        sq = mat(combine(e, B[0, i]), mat(A[i, :, 0], e[:, None])[..., 0])
        assert np.array_equal(sq, sq[0, 0]*np.eye(d, dtype=np.uint8))
        q.append(sq[0, 0])
    assert not q[0] and all(q[i] != 0 for i in range(1, m))
    assert all(q[i ^ j] == q[i] ^ q[j] for i, j in product(range(m), repeat=2))
    internal = A.copy()
    internal[0] = 0
    D = recover(internal, e, q)
    for i, j in product(range(m), repeat=2):
        assert np.array_equal(D[i, j], combine(B[i, j], A[i ^ j])), (name, i, j)
    h = rank(np.vstack([D[i, i].reshape(d*d, -1) for i in range(m)]))
    assert h == d
    print(name, "outer ordered pairs", (m*d)**2, "blocks", m*(m*d)**2,
          "dim H", h, "Q", list(map(int, q)), "OK", flush=True)


if __name__ == "__main__":
    check("16", model16())
    for n in (3, 4, 5):
        check(f"W({n})", witt(n))

