"""Exact sample checks over GF(256) for 169, 177 and 178."""
from itertools import product, combinations
from functools import lru_cache
import check_semisimple126 as base
from check_semisimple126 import (
    labels, basis, S, W, G, M, mul, sq, inv, sqrt, A, u, d, module,
    ordinary, tensor, add, axpy, apply, graded_derivations
)


def frame(semi, swap, s):
    P = [{i: 1} for i in range(6)]
    i, j = (1, 0) if semi else (3, 2)
    if swap:
        P[0], P[i] = P[i], P[0]
        if not semi:
            P[1], P[j] = P[j], P[1]
    else:
        P[0][i] = s
        if not semi:
            P[j][1] = s
    ans = []
    for biv in basis:
        col = {}
        for a, b in biv:
            for r, x in P[a].items():
                for t, y in P[b].items():
                    if r != t and {r, t} != {0, 1}:
                        add(col, labels.index(tuple(sorted((r,t)))), M[x][y])
        ans.append(col)
    return ans


@lru_cache(None)
def model(a, semi):
    return ordinary(a) if semi else module(0, (A[a], 0, 0, 0))


@lru_cache(None)
def change(a, semi, swap, s):
    X = model(a, semi)
    Y = [[apply([A0[i] for A0 in X], z) for i in W] for z in frame(semi, swap, s)]
    x = d[a] if semi else sq(A[a])
    if swap:
        o = {15: inv[x]}
    elif semi:
        o = {0: 1, 3: mul(s, inv[u[a]]), 12: mul(s, inv[u[a]]), 15: mul(sq(s), inv[x])}
    else:
        o = {0: 1, 2: s, 15: mul(sq(s), inv[x])}
    U = [o]
    for v in range(1,16):
        bit = v & -v
        U.append(apply(Y[bit.bit_length()-1], U[v ^ bit]))
    assert U[15] == ({0: x} if swap else {15: 1})
    for j, i in product(S, W):
        assert apply(U, X[j][i]) == apply(Y[j], U[i]), (semi, swap, a, i, j)
    for i, j in product(W, W):
        b = 0
        for r, v in U[i].items():
            b ^= mul(v, U[j].get(15-r, 0))
        assert b == (i+j == 15)
    return [{i: U[i][j] for i in W if j in U[i]} for j in W]


def mixed(a, b, semi, m, r):
    c = a ^ b
    if semi:
        S0 = sqrt[mul(u[a], u[b], u[c])]
        scale = mul(sqrt[mul(m, r)], inv[S0]) ^ 1
        seed = {k: mul(v, scale, inv[S0]) for k, v in base.Q(a, b).items()}
        x, y = A[a], A[b]
        factor = mul(m, inv[mul(d[a], d[b], d[c])])
        for i in W:
            v = [sq(d[b]), mul(x, y, sq(u[b])), mul(d[a], d[b]),
                 mul(x, y, sq(u[a])), sq(d[a])][i.bit_count()]
            if i in (3,12):
                v = mul(x, y, 1 ^ mul(x, y))
                add(seed, (i,i), mul(factor, x, y, x ^ y))
            add(seed, (i,15-i), mul(factor, v))
    else:
        seed = {(15 ^ (1 << i), 15 ^ (1 << (i ^ 1))): 1 for i in range(4)}
        x, y = sq(A[a]), sq(A[b])
        factor = mul(m, inv[mul(x, y, x ^ y)])
        for i in W:
            v = sq(y) if i == 0 else sq(x) if i == 15 else mul(x,y)
            add(seed, (i,15-i), mul(factor,v))
        add(seed, (13,13), m)
    add(seed, (15,15), r)
    return tensor(model(a, semi), model(b, semi), seed)


def run():
    count = 0
    for semi, swap in product([False, True], repeat=2):
        s = 13
        for a, b in combinations(G, 2):
            if a ^ b < b:
                continue
            U, V, Z = [change(h, semi, swap, s) for h in (a, b, a ^ b)]
            for m, r in [(0,0), (17,0), (0,49), (21,72)]:
                out = {}
                for (i,j,k), c in mixed(a,b,semi,m,r).items():
                    for x, u0 in U[i].items():
                        for y, v0 in V[j].items():
                            for z, w0 in Z[k].items():
                                add(out, (x,y,z), mul(c,u0,v0,w0))
                m1, r1 = (r,m) if swap else (m ^ mul(sq(s),r),r)
                expected = mixed(a,b,semi,m1,r1)
                assert out == expected, (semi, swap, a,b,m,r)
                count += 16**3
    print("All intertwining and pairing checks passed. Tensor entries:", count)
    # 153 with w=0 and t=0 is the pure semisimple table.
    old_w, old_t = base.w, base.t
    try:
        base.w = {i: base.zero for i in G}
        base.t = {i: 0 for i in G}
        T = base.check(153)
        ans = graded_derivations(T)
        assert ans == (1988,1964,24)
        print("Pure Q, graded system and dim Der:", ans, 112 + ans[-1])
    finally:
        base.w, base.t = old_w, old_t


if __name__ == "__main__":
    run()
