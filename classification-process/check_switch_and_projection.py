#!/usr/bin/env python3
"""Check the torus switches of note 35 and the failed projection rule in note 36."""
from itertools import combinations
from check_sixteen import A as z, B as b, I, O, mul, put, apply, table
from check_sixteen_center import sum_vec as lin, sq


def check_switch(row):
    # Polynomials in z and b over F_2. No division; the new H_i are
    # multiplied by their denominators. The input action is reconstructed.
    t, r = sq(z), z ^ sq(z)
    assert sq(r) == t ^ sq(t)
    first = row in ('II', 'IV')
    P = I if row != 'II' else O
    params = (I, b, P, O) if first else (O, O, I, I)

    def sub(poly):
        out = O
        for mon in poly:
            prod = I
            for arg in params:
                prod = mul(prod, *([arg] * (mon % 32)))
                mon //= 32
            assert not mon
            out ^= prod
        return out

    T = [[{j: sub(c) for j, c in vec.items() if sub(c)}
          for vec in col] for col in table()]
    # The odd projector pi is index 16.
    for i, col in enumerate(T):
        col.append({i:I} if i >= 8 else {})
    T.append([{i:I} if 8 <= i < 16 else {} for i in range(17)])
    E = [{i:I} for i in range(17)]
    H, K, pi = E[6], E[7], E[16]
    V = E[8:16]

    def br(x, y):
        return lin(*[(c, apply(T[i], y)) for i, c in x.items()])

    def times(s, x):
        return lin((s, x))

    def square(x, expected):
        for y in E[:16]:
            assert br(x, br(x, y)) == br(expected, y), (row, x, y)

    def outer_square(x, expected):
        # The coefficient at v0 in the action on v0 of the square,
        # minus the inner Cartan part detected by E12 and E23.
        def diag(i):
            return br(x, br(x, E[i])).get(i, O)
        value = diag(8) ^ mul(params[0], diag(2)) ^ mul(params[1], diag(0))
        assert value == expected, (row, x, value, expected)

    x = V[4 if first else 5]
    R = lin((I, H), (I, K), (I ^ b if first else I, pi))
    square(x, R)
    square(R, R)
    switched = lin((I, pi), (r, x), (t, R))
    square(switched, switched)
    if first:
        den = I ^ mul(I ^ b, t)
        h = H
        k = lin((I, K), (mul(I ^ b, r), x), (den ^ I, H))
        hden, kden = I, den
        shifts = [V[2], V[1], times(I ^ b, V[0]), V[5]]
        opp = 1
    else:
        den = I ^ t
        h = lin((I, H), (r, x), (t, K))
        k = K
        hden, kden = den, I
        shifts = [lin((I, V[3]), (I, V[4])), V[0], V[1], V[7]]
        opp = 3
    for u in (h, k):
        assert not br(switched, u)
    assert not br(h, k)
    new = []
    for i, shift in zip((0, 2, 4, opp), shifts):
        assert br(x, E[i]) == shift
        y = lin((I if i == 4 else I ^ t, E[i]), (r, shift))
        assert not br(switched, y)
        assert br(h, y) == (times(hden, y) if i in (2, 3, 4) else {})
        assert br(k, y) == (times(kden, y) if i in (0, 1, 4) else {})
        if i != opp:
            square(y, {})
        new.append(y)
    if first:
        assert br(switched, V[0]) == V[0]
        assert all(not br(y, V[0]) for y in new[:3])
        assert br(h, V[0]) == V[0]
        assert br(k, V[0]) == times(b ^ den ^ I, V[0])
        outer_square(new[3], mul(P, sq(I ^ t) ^ mul(sq(r), b)))
    else:
        outer_square(h, sq(r))
        outer_square(k, O)
        outer_square(new[3], sq(I ^ t))
    print(row, "switch identities in F2[z,b] OK")


def counterexample():
    # F_8 with alpha^3=alpha+1, represented in the basis 1,alpha,alpha^2.
    def product(*args):
        p = 1
        for y in args:
            value = 0
            while y:
                if y & 1:
                    value ^= p
                p = (p << 1) ^ (11 if p & 4 else 0)
                y >>= 1
            p = value
        return p

    def inv(u):
        return next(v for v in range(1,8) if product(u, v) == 1)

    def f(u):
        return 2 if u & 4 else 0

    def functional(mask):
        return tuple((mask & u).bit_count() % 2 for u in range(8))

    zero = functional(0)
    def bracket(x, y):
        a, X = x
        b, Y = y
        if not a or not b or a == b:
            return a ^ b, zero
        p, q = X[b], Y[a]
        A, B, D = 1 ^ f(a), 1 ^ f(b), 1 ^ f(a ^ b)
        Z = tuple(product(f(c), 1 ^ f(c), p, q, inv(A), inv(B))
                  ^ product(D, X[c], q, inv(A))
                  ^ product(D, Y[c], p, inv(B)) for c in range(8))
        assert not Z[a ^ b] and Z[a] == Z[b] == product(p, q)
        return a ^ b, Z

    basis = []
    for i in range(1,8):
        choices = [functional(m) for m in range(1,8) if not functional(m)[i]]
        basis.extend((i, F) for F in choices[:2])
    for x, y, z0 in combinations(basis, 3):
        J = [bracket(bracket(u,v), w)[1] for u,v,w in
             ((x,y,z0), (y,z0,x), (z0,x,y))]
        assert all(not (a ^ b0 ^ c) for a,b0,c in zip(*J))
    x, y = (1, functional(2)), (2, functional(1))
    assert x[1][4] == y[1][4] == 0
    assert bracket(x, y)[1][4] == 6 == product(2, 2) ^ 2
    print("Dimension 14 over F8: 364 Jacobi triples OK; [x,y](c) = alpha^2 + alpha")


if __name__ == '__main__':
    for row in ('II', 'IV', 'VI'):
        check_switch(row)
    counterexample()
