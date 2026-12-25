"""Notes 155-156: exact deformation in the three-space case, characteristic 2.
Uses the polynomial operations and the degree-six tensor of Note 154.
"""
from functools import lru_cache
from itertools import product
from check_semisimple_proportional import A, B, C, D, d, den, prod, mul, add, forms

if not __debug__:
    raise RuntimeError("Run without -O")

R = range(16)
identity = [{i: 1} for i in R]
pairs = [(i, j) for i in range(4) for j in range(i+1, 4)]
swap = [10, 11, 12, 13, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3]


def axpy(v, w, c=1):
    for i, t in w.items():
        add(v, i, mul(c, t))


def mv(M, v):
    out = {}
    for j, t in v.items():
        axpy(out, M[j], t)
    return out


def mm(M, N):
    return [mv(M, v) for v in N]


def plus(*ms):
    out = [{} for _ in R]
    for M in ms:
        for i in R:
            axpy(out[i], M[i])
    return out


def scale(M, t):
    return [{j: mul(x, t) for j, x in v.items()} for v in M]


def action(a, beta):
    # W(a,(0,beta,0,0)), beta=0 or 1 only.
    F = [[{} for m in R] for _ in range(4)]
    for i in range(4):
        for m in R:
            q = 1 << i
            if not (m & q) or (i == 1 and beta):
                F[i][m] = {m ^ q: 1}
    H = {}
    for i, j in pairs:
        h = [{} for _ in R]
        for m in R:
            if i == (j ^ 1):
                add(h[m], m, a ^ (m.bit_count() % 2))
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
            axpy(e[m], mv(F[j], e[m ^ q]))
        E.append(e)
    return F + [H[p] for p in pairs] + E


def weight(i):
    return (i & 1)-((i >> 1) & 1)


@lru_cache(None)
def operators(a):
    X = action(a, 0)
    Y = [plus(m, n) for m, n in zip(X, action(a, 1))]
    N = [{15: 1}]
    for i in range(1, 16):
        bit = i & -i
        N.append(mv(X[9+bit.bit_length()], N[i ^ bit]))
    Z = [mm(N, mm(Y[j], N)) for j in swap]
    return X, Y, Z, N


def verify_action(a):
    X, Y, Z, N = operators(a)
    h = mul(d(a), d(a))
    assert mm(N, N) == scale(identity, h)
    for i, j in product(R, R):
        assert N[i].get(15-j) == N[j].get(15-i)
        if N[i].get(j):
            assert weight(i) == weight(j)
    for i in range(14):
        assert mm(N, X[i]) == mm(X[swap[i]], N)
        for M in (Y[i], Z[i]):
            if any(M):
                assert i in (1, 7, 8, 11)
                for k, v in enumerate(M):
                    assert all(weight(j) == weight(k)+1 for j in v)
        assert not any(plus(mm(Y[i], Z[i]), mm(Z[i], Y[i])))
        for j in range(i):
            assert not any(plus(mm(Y[i], Z[j]), mm(Y[j], Z[i]),
                                mm(Z[i], Y[j]), mm(Z[j], Y[i])))
    print("Exchange operator, grading and mixed representation coefficients verified.")


def pull(T, M, slot):
    Y = {}
    for keys, t in T.items():
        # M is self-adjoint with respect to the complementary pairing.
        for j, x in M[15-keys[slot]].items():
            idx = list(keys)
            idx[slot] = 15-j
            add(Y, tuple(idx), mul(x, t))
    return Y


def transform(T, a, b):
    for j, h in enumerate((a, b, a ^ b)):
        T = pull(T, operators(h)[3], j)
    return T


def correction(a, b, slot):
    # Coefficient of beta_a^2 or beta_b^2 in the unnormalised Q.
    out = {}
    for (i, j, m), v in forms(a, b)[1].items():
        if m & 2:
            continue
        if slot == 0 and not i & 2:
            add(out, (i ^ 2, j, m ^ 2), v)
        if slot == 1 and not j & 2:
            add(out, (i, j ^ 2, m ^ 2), v)
    return out


@lru_cache(None)
def corrections(a, b):
    first = [correction(a, b, i) for i in (0, 1)]
    second = [transform(T, a, b) for T in first]
    return first, second


def verify_tensor(a, b):
    c = a ^ b
    u = den(a, b)
    Q = forms(a, b)[1]
    assert transform(Q, a, b) == {k: mul(u, v) for k, v in Q.items()}
    for family in range(2):
        X, Y = corrections(a, b)[family]
        Z, W = corrections(b, c)[family]
        assert X == {(k, i, j): v for (i, j, k), v in W.items()}
        T = X.copy()
        axpy(T, Y)
        assert T == {(k, i, j): v for (i, j, k), v in Z.items()}
        assert X == {(j, i, k): v for (i, j, k), v in corrections(b, a)[family][1].items()}
        assert all(sum(map(weight, k)) == -2 for k in set(X) | set(Y))
    plusT, minusT = corrections(a, b)
    # Multiply the mixed invariance equation by (d_a d_b d_c)^2.
    for i, j, n in product(range(2), range(2), range(14)):
        out = {}
        for k in (i, 2):
            Y = operators((a, b, c)[k])[1][n]
            axpy(out, pull(minusT[j], Y, k), u)
        for k in (j, 2):
            t = (a, b, c)[k]
            Z = operators(t)[2][n]
            scale0 = prod(*(d(v) for h, v in enumerate((a, b, c)) if h != k))
            axpy(out, pull(plusT[i], Z, k), mul(scale0, scale0))
        assert not out, (i, j, n)
    print("Symmetry, grading, mixed invariance and exchange of Q verified.")

def contract(out, T, U, coefficient, slots, lhs, rhs):
    # Two independent sets of slope coordinates, each indexed by a,b,c.
    for (i, j, m), v in T.items():
        for (k, l, n), w in U.items():
            if m+n != 15:
                continue
            mask = [0]*4
            for index, value in zip(slots, (i, j, k, l)):
                mask[index] = value
            h = prod(v, w, coefficient)
            for x, y in product(lhs, rhs):
                add(out, (tuple(mask), x, y), h)


def verify_pair(a, b):
    # The moment map has zero mixed correction since both deformations
    # are supported only on generators of degree -1.
    out = {}
    X, Y = corrections(a, b)
    for i, j in product(range(2), repeat=2):
        for slots in [(0, 2, 1, 3), (1, 2, 0, 3)]:
            contract(out, X[i], Y[j], 1, slots, [i], [j])
            contract(out, Y[j], X[i], 1, slots, [i], [j])
    assert not out
    print("All mixed coefficients of the two-module Jacobi identities verified.")


def verify_global():
    out = {}
    for i, j, k in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
        a, b, c = [(A, B, C)[t] for t in (i, j, k)]
        X, Y = corrections(a, b)
        Z, W = corrections(c, D)
        # Clear the common factors as in Note 156.
        rest = prod(d(a ^ c), d(b ^ c), 1 ^ a ^ c, 1 ^ b ^ c)
        left = prod(rest, d(a), d(b))
        right = prod(rest, d(c), d(D))
        for l, m in product(range(2), repeat=2):
            first = [[i], [j]][l]
            second = [[k], [0, 1, 2]][m]
            contract(out, X[l], W[m], left, [i, j, k, 3], first, second)
            contract(out, Y[l], Z[m], right, [i, j, k, 3], second, first)
    assert not out, (len(out), list(out)[:3])
    print("All mixed coefficients of the global Jacobi identities verified.")


if __name__ == "__main__":
    verify_action(A)
    verify_tensor(A, B)
    verify_pair(A, B)
    verify_global()
