"""Note 152. Global Jacobi identity for proportional nilpotent characters.
Polynomials over F2 in X=a^2, Y=b^2, Z=c^2. No external packages.
"""
from functools import lru_cache
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")

# A monomial of exponents (i,j,k) is represented by i+32*j+1024*k.
# The largest degree of any polynomial in this check is < 32.
zero, one = frozenset(), frozenset([0])
X, Y, Z = (frozenset([n]) for n in (1, 32, 1024))
D = X ^ Y ^ Z
all_forms = [X, Y, Z, D, X ^ Y, Y ^ Z, Z ^ X]


@lru_cache(None)
def mul(p, q):
    out = set()
    for x in p:
        for y in q:
            z = x + y
            assert (z % 32) + ((z // 32) % 32) + (z // 1024) < 32
            if z in out:
                out.remove(z)
            else:
                out.add(z)
    return frozenset(out)


def prod(args):
    v = one
    for p in args:
        v = mul(v, p)
    return v


def add(row, key, val):
    s = row.get(key, zero) ^ val
    if s:
        row[key] = s
    else:
        row.pop(key, None)


def tensors(x, y):
    # Polynomial coefficients before multiplication by mu, 1, r.
    # Keys 0,1,2 correspond to P,Q,R.
    T = {}
    for i in range(1, 15):
        T[i, 15-i, 0, 0] = mul(x, y)
    T[0, 15, 0, 0] = mul(y, y)
    T[15, 0, 0, 0] = mul(x, x)
    T[13, 13, 0, 0] = prod([x, y, x ^ y])
    for i in range(4):
        T[15 ^ (1 << i), 15 ^ (1 << (i ^ 1)), 0, 1] = one
    T[15, 15, 0, 2] = one
    for m in range(1, 16):
        q = m & -m
        for (i, j, k, s), h in list(T.items()):
            if k != m ^ q:
                continue
            if i & q:
                add(T, (i ^ q, j, m, s), h)
            elif q == 1:
                add(T, (i ^ q, j, m, s), mul(h, x))
            if j & q:
                add(T, (i, j ^ q, m, s), h)
            elif q == 1:
                add(T, (i, j ^ q, m, s), mul(h, y))
    return T


def slices(x, y):
    T = tensors(x, y)
    assert T == {(k, i, j, s): h for (i, j, k, s), h in tensors(y, x ^ y).items()}
    assert T == {(j, i, k, s): h for (i, j, k, s), h in tensors(y, x).items()}
    out = [[] for _ in range(16)]
    for (i, j, k, s), h in T.items():
        out[k].append((i, j, s, h))
    return out


def rows():
    matrix = {}
    x, y, z = X, Y, Z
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
    assert mat[0, 1, 6, 11] == {
        1: mul(Y, X ^ Y), 12: mul(D, X ^ D), 19: mul(Z, X ^ Z)}
    assert mat[0, 7, 15, 11] == {5: one, 16: one, 25: one}
    assert mat[1, 2, 13, 14] == {11: mul(Y, Z), 15: mul(X, D)}
    # Formal basis of bilinear values on ab,bc,ca.
    pairs = [((0,), (1, 2)), ((1,), (2, 0)), ((2,), (0, 1))]
    factors = []
    x, y, z = X, Y, Z
    for o in range(3):
        factors.append(([x, y, x ^ y], [z, D, x ^ y]))
        x, y, z = y, z, x
    # Multiply each channel by the same nonzero denominator.
    # Separate PP, PQ, PR, QQ, QR, RR and substitute r = lambda*m.
    rules = {}
    for o, s, t in product(range(3), repeat=3):
        den = all_forms * 2
        if s == 0:
            for p in factors[o][0]:
                den.remove(p)
        if t == 0:
            for p in factors[o][1]:
                den.remove(p)
        left = pairs[o][0] if s != 1 else (-1,)
        right = pairs[o][1] if t != 1 else (-1,)
        keys = [(tuple(sorted((s, t))), tuple(sorted((i, j))))
                for i, j in product(left, right)]
        rules[9*o + 3*s + t] = prod(den), keys
    for mask, row in mat.items():
        out = {}
        for j, p in row.items():
            f, keys = rules[j]
            h = mul(f, p)
            for key in keys:
                add(out, key, h)
        assert not out, (mask, out)
    print("Cyclic symmetry, three necessary rows and all 65536 identities verified.")
    print("Rows with a contribution before substitution:", len(mat))


if __name__ == "__main__":
    certify()
