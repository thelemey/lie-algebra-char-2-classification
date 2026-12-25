"""Exact tensor calculations for Note 150. Standard library only.
The exponent i + 64*j denotes A^i B^j. No coefficient has A-degree >= 64.
"""
from check_orthogonal64 import (
    mul, add, axpy, pairs, rank_bound, evaluate, R, pair_action
)
from itertools import combinations


if not __debug__:
    raise RuntimeError("Run without -O")

A, B = 2, 1 << 64
dual = [11, 10, 13, 12, 9, 8, 7, 6, 5, 4, 1, 0, 3, 2]


def sq(x):
    return mul(x, x)


def action(x, w):
    F = [[{m ^ (1 << i): sq(w[i])} if w[i] else {} for m in R]
         for i in range(4)]
    for i in range(4):
        for m in R:
            if not m & (1 << i):
                F[i][m] = {m ^ (1 << i): 1}
    H = {}
    for i, j in pairs:
        h = [{} for _ in R]
        for m in R:
            if i == (j ^ 1):
                add(h[m], m, x ^ (m.bit_count() % 2))
            for u, v in [(i, j), (j, i)]:
                q = 1 << (u ^ 1)
                if m & q:
                    axpy(h[m], F[v][m ^ q])
        H[i, j] = H[j, i] = h
        H[i, i] = H[j, j] = [{} for _ in R]
    E = []
    for i in range(4):
        e = [{} for _ in R]
        for m in range(1, 16):
            q = m & -m
            j = q.bit_length()-1
            axpy(e[m], H[i, j][m ^ q])
            for k, d in e[m ^ q].items():
                axpy(e[m], F[j][k], d)
        E.append(e)
    X = F + [H[p] for p in pairs] + E
    for M in X:
        for i in R:
            for j in R:
                assert M[i].get(15-j, 0) == M[j].get(15-i, 0)
    return X


def apply(M, v):
    out = {}
    for i, a in v.items():
        axpy(out, M[i], a)
    return out


def nil_simple(X):
    # The joint kernel of F_i + w_i is the product of the four F_i + w_i.
    # Here w=(1,0,0,0).
    basis = {}
    todo = [{14: 1, 15: 1}]
    while todo:
        v = todo.pop()
        while v:
            i = max(v)
            if i not in basis:
                basis[i] = v
                todo.extend(apply(M, v) for M in X)
                break
            axpy(v, basis[i])
    assert len(basis) == 16


def semi_seeds(Y, independent):
    # Reconstruct the map W_a -> W_b by commuting with E_i, multiplied by d^2.
    d = sq(A) ^ A
    P, Q, R0 = {15: 1}, {3: 1, 12: 1}, {0: 1}
    seeds = []
    for v in ([Q, R0] if independent else [P, Q, R0]):
        out = {}
        for m in R:
            y = v.copy()
            for i in range(4):
                if m & (1 << i):
                    y = apply(Y[i+10], y)
            if m in (3, 12):
                targets = {m: A, m ^ 15: sq(A)}
            else:
                j = sum(1 << (i ^ 1) for i in range(4) if m & (1 << i))
                targets = {15 ^ j: [sq(d), mul(A, 1 ^ sq(A)), d, A, 1][m.bit_count()]}
            for i, r in targets.items():
                for j, s in y.items():
                    add(out, 16*i+(15-j), mul(r, s))
        seeds.append(out)
    return seeds, sq(d)


def nil_seeds(independent):
    Q = {i: 1 for i in [123, 183, 222, 237]}
    R0 = {255: 1}
    P = {15*i+15: sq(A) for i in range(1, 15)}
    P.update({15: sq(sq(A)), 240: 1, 221: sq(A) ^ sq(sq(A))})
    return ([Q, R0] if independent else [P, Q, R0]), 1


def tensors(X, Y, Z, seeds, nil):
    equations = []
    for n in range(4, 14):
        for i in R:
            for j in R:
                row = pair_action(X[n], Y[n], i, j)
                add(row, 16*i+j, Z[n][0].get(0, 0))
                if row:
                    equations.append(row)
    for v in seeds:
        assert all(not evaluate(r, v) for r in equations)
    if nil:
        assert rank_bound(equations) == 256-len(seeds)
    Ts = []
    for v in seeds:
        T = [v]
        for m in range(1, 16):
            q = m & -m
            n = q.bit_length()-1
            col = {}
            for i in R:
                for j in R:
                    add(col, 16*i+j, evaluate(pair_action(X[n], Y[n], i, j), T[m ^ q]))
            T.append(col)
        Ts.append({(k//16, k%16, m): c for m, r in enumerate(T) for k, c in r.items()})
    return Ts


def moment(X):
    # Column s of the action paired against the complementary basis.
    return [[(n, M[i][15-j]) for n, M in enumerate(X) if 15-j in M[i]]
            for i in R for j in R]


def internal(X):
    # The moment map is alternating and satisfies Jacobi on one W.
    p = moment(X)
    assert all(not p[17*i] for i in R)
    for i, j, k in combinations(R, 3):
        v = {}
        for a, b, c in [(i, j, k), (k, i, j), (j, k, i)]:
            for n, x in p[16*a+b]:
                axpy(v, X[dual[n]][c], x)
        assert not v


def invariant(X, Y, Z, Ts):
    # Check all S generators on all three slots of every trilinear form.
    for T in Ts:
        for x, y, z in zip(X, Y, Z):
            defect = {}
            for (i, j, k), c in T.items():
                for a, t in x[15-i].items():
                    add(defect, (15-a, j, k), mul(t, c))
                for b, t in y[15-j].items():
                    add(defect, (i, 15-b, k), mul(t, c))
                for m, t in z[15-k].items():
                    add(defect, (i, j, 15-m), mul(t, c))
            assert not defect


def pair_equations(X, Y, Ts, denom):
    p = moment(X)
    coeff = [{} for _ in range(256)]
    for s, T in enumerate(Ts):
        for (i, j, m), v in T.items():
            coeff[16*i+j].setdefault(m, []).append((s, v))
    for i, j in combinations(R, 2):
        for k, l in combinations(R, 2):
            h = 0
            for n, x in p[16*i+j]:
                h ^= mul(x, Y[dual[n]][k].get(15-l, 0))
            out = {}
            if h:
                out["const"] = mul(h, sq(denom))
            for u, v in [(i, j), (j, i)]:
                L, D = coeff[16*u+k], coeff[16*v+l]
                for m, first in L.items():
                    second = D.get(15-m, ())
                    for s, x in first:
                        for t, y in second:
                            add(out, tuple(sorted((s, t))), mul(x, y))
            if out:
                yield (i, j, k, l), out


def run(nil, w, independent):
    u = [int(nil), 0, 0, 0]
    v = [x ^ y for x, y in zip(u, w)]
    X = action(0 if nil else A, u)
    Y = action(0 if nil else B, w)
    Z = action(0 if nil else A ^ B, v)
    if nil:
        nil_simple(X)
        seeds, denom = nil_seeds(independent)
    else:
        seeds, denom = semi_seeds(Y, independent)
    Ts = tensors(X, Y, Z, seeds, nil)
    invariant(X, Y, Z, Ts)
    for module in (X, Y, Z):
        internal(module)
    print("nil", nil, "w", w, "dimension", len(Ts), flush=True)
    d = 1 if nil else sq(A)^A
    qcoeff = 1 if nil else mul(mul(A^1, B^1), A^B^1)
    pcoeff = 0 if nil else mul(mul(A, B), A^B)
    checked = 0
    for rotation in range(3):
        for idx, row in pair_equations(X, Y, Ts, denom):
            const = row.pop("const", 0)
            if idx == (0, 7, 3, 11) and not rotation:
                assert const == sq(denom)
                checked += 1
            qindex = 0 if independent else 1
            assert mul(sq(d), row.pop((qindex, qindex), 0)) == mul(qcoeff, const)
            if not independent:
                assert mul(sq(d), row.pop((0, 2), 0)) == mul(pcoeff, const)
            assert not row
        X, Y, Z = Y, Z, X
        Ts = [{(j, k, i): c for (i, j, k), c in T.items()} for T in Ts]

    assert checked == 1
    print("verified 43200 rows")


if __name__ == "__main__":
    run(False, [0]*4, False)
    run(False, [1, 0, 0, 0], True)
    run(True, [A, 0, 0, 0], False)
    run(True, [0, A, 0, 0], True)
    run(True, [0, 1, 0, 0], True)  # allowed specialization excluded by unit()
    run(True, [0, 0, 1, 0], True)
