"""Note 154: exact identities for the three equal-plane types of tensor.
Independent of external packages. Variables are the three highest weights.
"""
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run without -O")


# Bit i+64*j+4096*k is the coefficient of a^i b^j c^k over F2.
A, B, C = 2, 1 << 64, 1 << 4096
D = A ^ B ^ C


def mul(x, y):
    if x.bit_count() > y.bit_count():
        x, y = y, x
    v = 0
    while x:
        bit = x & -x
        x ^= bit
        v ^= y << (bit.bit_length()-1)
    return v


def prod(*xs):
    r = 1
    for p in xs:
        r = mul(r, p)
    return r


def d(a):
    return mul(a, a ^ 1)


def den(a, b):
    return prod(d(a), d(b), d(a ^ b))


def add(row, j, x):
    y = row.get(j, 0) ^ x
    if y:
        row[j] = y
    else:
        row.pop(j, None)


@lru_cache(None)
def forms(a, b):
    # P (scaled by d_a^2), Q (scaled by d_a), I, from Note 150.
    P = {(0, 15, 0): mul(d(b), d(b)), (15, 0, 0): mul(d(a), d(a))}
    Q = {}
    I = {(15, 15, 0): 1}
    for i in range(1, 15):
        t = i.bit_count()
        P[i, i ^ 15, 0] = prod(a, b, (1 ^ a) if t >= 2 else (1 ^ b),
                               (1 ^ b) if t <= 2 else (1 ^ a))
    for i in [3, 12]:
        P[i, i ^ 15, 0] = prod(a, b, 1 ^ mul(a, b))
        P[i, i, 0] = prod(a, b, a ^ b)
        Q[i, 15, 0] = d(b)
        Q[15, i, 0] = d(a)
    for i in range(4):
        Q[15 ^ (1 << i), 15 ^ (1 << (i ^ 1)), 0] = mul(a ^ 1, b ^ 1)
    for T in (P, Q, I):
        for m in range(1, 16):
            bit = m & -m
            for (i, j, k), h in list(T.items()):
                if k != m ^ bit:
                    continue
                if i & bit:
                    add(T, (i ^ bit, j, m), h)
                if j & bit:
                    add(T, (i, j ^ bit, m), h)
    return P, Q, I


def slices(a, b):
    out = [[] for _ in range(16)]
    for s, T in enumerate(forms(a, b)):
        assert T == {(k, i, j): h for (i, j, k), h in forms(b, a ^ b)[s].items()}
        assert T == {(j, i, k): h for (i, j, k), h in forms(b, a)[s].items()}
        for (i, j, k), h in T.items():
            out[k].append((i, j, s, h))
    return out


def rows():
    matrix = {}
    x, y, z = A, B, C
    for o in range(3):
        t, u = slices(x, y), slices(z, D)
        for k in range(16):
            for i, j, s, h in t[k]:
                for a, b, r, g in u[15-k]:
                    ijk = (i, j, a)
                    mask = ijk[3-o:] + ijk[:3-o] + (b,)
                    add(matrix.setdefault(mask, {}), 9*o + 3*s + r, mul(h, g))
        x, y, z = y, z, x
    return matrix

def certify():
    mat = rows()
    a, b, c, e = A, B, C, D
    assert mat[5, 10, 6, 9] == {2: prod(d(a), d(b)), 6: prod(d(c), d(e))}
    assert mat[0, 15, 15, 15] == {8: 1, 17: 1, 26: 1}
    assert mat[0, 0, 0, 15][0] == prod(d(a ^ b), d(a ^ b), d(e), d(e))
    assert set(mat[0, 0, 0, 15]) == {0, 9, 18}
    assert set(mat[1, 2, 0, 15]) == {1, 3, 10, 19}
    assert mat[1, 2, 0, 15][3] == prod(d(a ^ b), d(e), d(e))
    assert set(mat[1, 14, 15, 12]) == {5, 7, 16, 25}
    assert mat[1, 14, 15, 12][5] == mul(1 ^ a, 1 ^ b)
    print("Cyclic symmetry and five necessary rows verified.")
    quad, linear = {}, {}
    for o in range(3):
        h, j, k = d(a ^ b), d(b ^ c), d(c ^ a)
        u, v, w, t = a ^ 1, b ^ 1, c ^ 1, 1 ^ a ^ b
        # Numerators of Z_i, Z_j in the common three symbolic coefficients.
        left = [1, prod(a, b, a ^ b), den(a, b)]
        right = [1, prod(c, e, c ^ e), den(c, e)]
        # Free variables R_ab,R_bc,R_ca. Multiply by u_a u_b u_c.
        direct = {o: prod(u, v, w)}
        opposite = {o: prod(w, d(c)), (o+1) % 3: prod(w, t, u),
                    (o+2) % 3: prod(w, t, v)}
        rest = prod(j, k, b ^ c ^ 1, c ^ a ^ 1)
        for i in range(3):
            for r in range(3):
                key = 9*o + 3*i + r
                quad[key] = prod(left[i], right[r], j, j, k, k)
                linear[key] = []
                if r == 1:
                    factor = prod(rest, d(c), d(e), left[i])
                    for l, x in direct.items():
                        linear[key].append(((i, l), mul(x, factor)))
                if i == 1:
                    factor = prod(rest, d(a), d(b), right[r])
                    for l, x in opposite.items():
                        linear[key].append(((r, l), mul(x, factor)))
        a, b, c = b, c, a
    for mask, row in mat.items():
        # No relation between the three coefficients of Z is assumed in
        # the linear identity. In the quadratic one the middle square is KL.
        lin = {}
        q = [{}, {}, {}]
        for key, value in row.items():
            o, s = divmod(key, 9)
            i, j = divmod(s, 3)
            add(q[o], i+j, mul(value, quad[key]))
            for k, f in linear[key]:
                add(lin, k, mul(value, f))
        assert not lin, (mask, "linear")
        assert q[0] == q[1] == q[2], (mask, "quadratic")
    print("Linear cancellation and equal quadratic contractions: all 65536 masks.")
    print("Rows with a contribution before substitution:", len(mat))


if __name__ == "__main__":
    certify()
