"""Notes 164-167. Construct the four tables of ranks 5, 6, 7 over GF(256).

python3 check_nil_partitions.py
python3 check_nil_partitions.py 3 1 1
No external packages. For the field conventions see check_semisimple126.py.
A vector is a dict {basis_index: nonzero_coefficient}. Matrices are columns.
"""
import sys
from itertools import product, combinations
from check_semisimple126 import (
    M, sqrt, sq, inv, add, apply, axpy, S, W, basis, labels, br, dual,
    module, tensor, mul
)

R = range(3)
units = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]


def cross(a, b):
    return tuple(M[a[j]][b[k]] ^ M[b[j]][a[k]]
                 for j, k in [(1, 2), (2, 0), (0, 1)])


def dot(a, b):
    return M[a[0]][b[0]] ^ M[a[1]][b[1]] ^ M[a[2]][b[2]]


def pair_frame(a, b):
    """det(e,y,z)=1, e wedge y=a, e wedge z=b, bivectors as covectors."""
    e = cross(a, b)
    h = next(x for x in units if dot(x, e))
    r = inv[dot(h, e)]
    y, z = [tuple(M[r][q] for q in cross(h, c)) for c in (a, b)]
    assert cross(e, y) == a and cross(e, z) == b and dot(e, cross(y, z)) == 1
    return e, y, z


def individual(a):
    return pair_frame(a, next(b for b in units if any(cross(a, b))))


def covectors(B):
    return tuple(cross(B[j], B[k]) for j, k in [(1, 2), (2, 0), (0, 1)])


def inverse(B):
    return tuple(zip(*covectors(B)))


def transport(B):
    # S in a local symplectic frame, expressed in the global frame.
    cols = [{2*j+p: c for j, c in enumerate(A[i]) if c}
            for i in R for p, A in enumerate((B, covectors(B)))]
    result = []
    for biv in basis:
        col = {}
        for i, j in biv:
            for a, x in cols[i].items():
                for b, y in cols[j].items():
                    if a != b and {a, b} != {0, 1}:
                        add(col, labels.index(tuple(sorted((a, b)))), M[x][y])
        result.append(col)
    return result


def reframe(X, B):
    return [[apply([A[i] for A in X], s) for i in W] for s in transport(B)]


def elim(rows):
    pivots = {}
    for row in rows:
        v = row.copy()
        while v:
            p = min(v)
            if p not in pivots:
                pivots[p] = {i: M[inv[v[p]]][c] for i, c in v.items()}
                break
            axpy(v, pivots[p], v[p])
    return pivots


def isometry(X, B, model):
    # From the local model in B to the chosen module X.
    Y = reframe(X, B)
    rows = [{i: A[i][j] for i in W if j in A[i]} for A in Y[4:] for j in W]
    pivots = elim(rows)
    free, = set(W) - pivots.keys()
    vec = {free: 1}
    for p in sorted(pivots, reverse=True):
        for i, c in pivots[p].items():
            if i != p and i in vec:
                add(vec, p, M[c][vec[i]])
    T = [vec]
    for m in range(1, 16):
        bit = m & -m
        T.append(apply(Y[bit.bit_length()-1], T[m ^ bit]))

    def pairing(x, y):
        v = 0
        for i, c in x.items():
            v ^= M[c][y.get(15-i, 0)]
        return v

    mu = pairing(T[0], T[15])
    assert mu
    r = inv[sqrt[mu]]
    T = [{i: M[r][c] for i, c in col.items()} for col in T]
    assert all(pairing(T[i], T[j]) == int(i+j == 15) for i, j in product(W, W))
    assert all(apply(T, model[s][i]) == apply(Y[s], T[i]) for s, i in product(S, W))
    return T


def mixed(chars, modules, a, b):
    A, B = chars[a], chars[b]
    x = (0, 1, 0, 0)
    if any(cross(A, B)):
        frame, y = pair_frame(A, B), (0, 0, 0, 1)
    else:
        p = next(i for i in R if A[i])
        frame, y = individual(A), (0, M[B[p]][inv[A[p]]], 0, 0)
    z = tuple(i ^ j for i, j in zip(x, y))
    X, Y, Z = (module(0, v) for v in (x, y, z))
    C, D, E = (isometry(modules[s], frame, H) for s, H in
               [(a, X), (b, Y), (a ^ b, Z)])
    seed = {(15 ^ (1 << i), 15 ^ (1 << (i ^ 1))): 1 for i in range(4)}
    out = {}
    for (i, j, k), c in tensor(X, Y, seed).items():
        for t, u in C[15-i].items():
            for v, w in D[15-j].items():
                for p, q in E[15-k].items():
                    add(out, (15-t, 15-v, 15-p), mul(c, u, w, q))
    return out


def table(parts):
    assert len(parts) == 3 and all(1 <= i <= 8 for i in parts)
    m = sum(parts)
    G = range(1, 1 << m)
    chars = {a: tuple((a >> sum(parts[:i])) & ((1 << parts[i])-1) for i in R)
             for a in G}
    modules = {a: reframe(module(0, (0, 1, 0, 0)), inverse(individual(chars[a])))
               for a in G}
    n = 14 + len(G)*16
    T = [[{} for j in range(n)] for i in range(n)]

    def idx(a, i):
        return 14+16*(a-1)+i

    for s, t in product(S, S):
        T[s][t] = br[s][t].copy()
    for a in G:
        for i, s in product(W, S):
            for j, c in modules[a][s][i].items():
                T[s][idx(a, i)][idx(a, j)] = c
                T[idx(a, i)][s][idx(a, j)] = c
                T[idx(a, i)][idx(a, 15-j)][dual[s]] = c
    for a, b in combinations(G, 2):
        c = a ^ b
        if c < b:
            continue
        for (i, j, k), val in mixed(chars, modules, a, b).items():
            for h, l, r in [(idx(a, i), idx(b, j), idx(c, k)),
                            (idx(b, j), idx(c, k), idx(a, i)),
                            (idx(c, k), idx(a, i), idx(b, j))]:
                v = 14 + ((r-14) ^ 15)
                T[h][l][v] = T[l][h][v] = val
    return T


def jacobi(T):
    n = range(len(T))
    assert all(not T[i][i] for i in n)
    assert all(T[i][j] == T[j][i] for i, j in combinations(n, 2))
    rows = [[tuple(x.items()) for x in line] for line in T]
    count = 0
    for i, j, k in combinations(n, 3):
        v = {}
        for p, c in rows[i][j]:
            axpy(v, T[p][k], c)
        for p, c in rows[j][k]:
            axpy(v, T[p][i], c)
        for p, c in rows[k][i]:
            axpy(v, T[p][j], c)
        assert not v, (i, j, k, v)
        count += 1
    return count


def recover(T):
    """Use just the bracket. Eliminate inner actions before squaring again."""
    n = len(T)

    def packed(A):
        # The first n*n slots are for off-diagonal entries only.
        return {(i*n+j if i != j else n*n+i): c
                for i, x in enumerate(A) for j, c in x.items()}

    inner = elim(packed(A) for A in T)
    assert len(inner) == n and max(inner) < n*n

    def residual(A):
        v = packed([apply(A, x) for x in A])
        while v:
            p = min(v)
            if p >= n*n:
                break
            assert p in inner, "This basis does not give diagonal residuals"
            axpy(v, inner[p], v[p])
        return v

    C = list(elim(residual(A) for A in T).values())
    dims = [0, len(C)]
    while True:
        enlarged = elim(C + [{i: sq(c) for i, c in v.items()} for v in C])
        if len(enlarged) == len(C):
            break
        C = list(enlarged.values())
        dims.append(len(C))
    jumps = [r-l for l, r in zip(dims, dims[1:])]
    lengths = tuple(sum(j >= i for j in jumps) for i in range(1, jumps[0]+1))
    return dims, lengths


def verify(parts):
    T = table(parts)
    dims, recovered = recover(T)
    assert recovered == tuple(sorted(parts, reverse=True))
    print("Dimension", len(T), "square dimensions", dims, "partition", recovered,
          flush=True)
    print("All Jacobi triples checked:", jacobi(T), flush=True)


if __name__ == "__main__":
    cases = [(1, 1, 1), (2, 1, 1), (3, 1, 1), (2, 2, 1)]
    if len(sys.argv) > 1:
        if len(sys.argv) != 4:
            raise SystemExit("Pass three parts or no arguments")
        p = tuple(map(int, sys.argv[1:]))
        if min(p) < 1 or sum(p) > 6:
            raise SystemExit("Use positive parts of total at most 6 for this test")
        cases = [p]
    for parts in cases:
        verify(parts)
