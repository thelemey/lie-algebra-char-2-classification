"""Direct tests of complete 126-dimensional examples of Notes 153-155.

Standard library only. GF(256), modulus t^8+t^4+t^3+t+1.
Build S as bivectors and compute its brackets by symplectic contractions.
Generate the module matrices by commuting generators through PBW monomials.
No imports from the symbolic certificates.
"""
from functools import lru_cache, reduce
from itertools import combinations, product
from operator import xor

if not __debug__:
    raise RuntimeError("Run without -O")


def raw(a, b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        a = (a << 1) ^ (283 if a & 128 else 0)
        b >>= 1
    return v


M = [bytes(raw(x, y) for y in range(256)) for x in range(256)]
inv = [0]+[v.index(1) for v in M[1:]]
sqrt = {M[x][x]: x for x in range(256)}


def mul(*args):
    v = 1
    for a in args:
        v = M[v][a]
    return v


def sq(a):
    return M[a][a]


def add(v, i, c):
    z = v.get(i, 0) ^ c
    if z:
        v[i] = z
    else:
        v.pop(i, None)


def axpy(v, y, c=1):
    if c:
        row = M[c]
        for j, b in y.items():
            add(v, j, row[b])


def apply(action, vector):
    y = {}
    for j, c in vector.items():
        axpy(y, action[j], c)
    return y


def degree2(i, j):
    return tuple(sorted((i, j)))


# Coordinates e,f,u0,u1,u2,u3. The last two pairs are paired as 01 and 23.
labels = [(1, j) for j in range(2, 6)] + list(combinations(range(2, 6), 2))
labels += [(0, j) for j in range(2, 6)]
basis = [[(i, j), (0, 1)] if i == (j ^ 1) else [(i, j)] for i, j in labels]


def bivector_bracket(X, Y):
    out = {}
    for (i, j), (k, l) in product(X, Y):
        for a, b in [(i, j), (j, i)]:
            for c, e in [(k, l), (l, k)]:
                if a == (c ^ 1) and b != e:
                    add(out, degree2(b, e), 1)
    assert sum(i == (j ^ 1) for i, j in out) % 2 == 0
    return {labels.index(k): v for k, v in out.items() if k != (0, 1)}


def pair(X, Y):
    return sum(degree2(i ^ 1, j ^ 1) in Y for i, j in X) % 2


S = range(14)
W = range(16)
br = [[bivector_bracket(x, y) for y in basis] for x in basis]
dual = [[pair(x, y) for y in basis].index(1) for x in basis]
assert all(sum(pair(x, y) for y in basis) == 1 for x in basis)


def module(a, w):
    @lru_cache(None)
    def act(s, i):
        if s < 4:
            bit = 1 << s
            c = sq(w[s]) if i & bit else 1
            return {i ^ bit: c} if c else {}
        if i == 0:
            return {0: a} if len(basis[s]) == 2 else {}
        b = i & -i
        r = b.bit_length()-1
        out = {}
        for j in br[s][r]:
            axpy(out, act(j, i ^ b))
        for k, v in act(s, i ^ b).items():
            axpy(out, act(r, k), v)
        return out
    return [[act(s, m) for m in W] for s in S]


def ext(q, x):
    return reduce(xor, (v for i, v in enumerate(x) if q >> i & 1), 0)


G = range(1, 8)
A = {i: ext(i, [2, 4, 8]) for i in G}
t = {i: ext(i, [17, 33, 71]) for i in G}
d = {i: A[i] ^ sq(A[i]) for i in G}
lam = {i: sqrt[d[i]] for i in G}
u = {i: 1 ^ A[i] for i in G}
zero = (0, 0, 0, 0)
w = {i: tuple(ext(i, x) for x in [(1, 2, 4), (7, 5, 6), (0, 4, 0), (0, 0, 1)])
     for i in G}
alpha = {i: ext(i, [0, 1, 0]) for i in G}
beta = {i: ext(i, [0, 0, 1]) for i in G}


@lru_cache(None)
def ordinary(a):
    return module(A[a], zero)


@lru_cache(None)
def exchange(a):
    J = [{15: inv[d[a]]}]
    for m in range(1, 16):
        b = m & -m
        J.append(apply(ordinary(a)[9+b.bit_length()], J[m ^ b]))
    assert all(apply(J, J[m]) == {m: 1} for m in W)
    return J


def skew_module(a, b):
    return module(A[a], (0, b, 0, 0))


def triangle_module(a):
    plus = skew_module(a, beta[a])
    minus = skew_module(a, alpha[a])
    J = exchange(a)
    for s, (i, j) in enumerate(labels):
        swap = labels.index((i ^ 1, j)) if i < 2 else s
        for m in W:
            axpy(plus[s][m], apply(J, apply(minus[swap], J[m])))
            axpy(plus[s][m], ordinary(a)[s][m])
    return plus


def tensor(X, Y, seed):
    # Recover T by moving F on the last slot.
    rows = [seed]
    for m in range(1, 16):
        q = m & -m
        r = q.bit_length()-1
        old = rows[m ^ q]
        out = {}
        for i, j in product(W, repeat=2):
            for k, v in X[r][i].items():
                add(out, (i, j), M[v][old.get((k, j), 0)])
            for k, v in Y[r][j].items():
                add(out, (i, j), M[v][old.get((i, k), 0)])
        rows.append(out)
    return {(i, j, k): v for k, row in enumerate(rows) for (i, j), v in row.items()}


def Q(a, b):
    res = {}
    for i in [3, 12]:
        res[i, 15] = d[b]
        res[15, i] = d[a]
    for j in range(4):
        res[15 ^ (1 << j), 15 ^ (1 << (j ^ 1))] = M[u[a]][u[b]]
    return res


def h(a):
    i, j, k, l = w[a]
    return M[i][j] ^ M[k][l]


def build_tensor(kind, a, b, modules):
    c = a ^ b
    denom = sqrt[mul(u[a], u[b], u[c])]
    f = M[lam[a]][t[b]] ^ M[lam[b]][t[a]]
    if kind == 153:
        seed = Q(a, b)
        r = f ^ M[denom][ext(7, [M[h(i)][inv[u[i]]] for i in (a, b, c)])]
        add(seed, (15, 15), M[denom][r])
        return tensor(modules[a], modules[b], seed)
    if kind == 154:
        K, L = 13, 27
        # Derive the seed from Note 150 using E_I on t_a, not the
        # closed formula for P of Note 154.
        p0 = mul(d[a], d[a], denom, K, f, inv[mul(d[a], d[b], d[c])])
        q0 = mul(d[a], 1 ^ mul(f, sqrt[mul(K, L)], inv[denom]))
        r0 = mul(denom, L, f)
        image = {}
        for j, v in [(15, p0), (3, q0), (12, q0), (0, r0)]:
            add(image, j, v)
        # E_I t_a = d_a J_a w_I, J_a is involutory.
        seed = {}
        for i in W:
            v = {}
            for m, k in exchange(a)[i].items():
                y = image
                for j in range(4):
                    if m >> j & 1:
                        y = apply(modules[b][10+j], y)
                axpy(v, y, mul(k, inv[d[a]]))
            for j, k in v.items():
                seed[i, 15-j] = k
        return tensor(modules[a], modules[b], seed)
    plus = tensor(skew_module(a, beta[a]), skew_module(b, beta[b]), Q(a, b))
    neg = tensor(skew_module(a, alpha[a]), skew_module(b, alpha[b]), Q(a, b))
    axpy(neg, tensor(ordinary(a), ordinary(b), Q(a, b)))
    for (i, j, k), v in neg.items():
        for x, y, z in product(exchange(a)[15-i], exchange(b)[15-j], exchange(c)[15-k]):
            add(plus, (15-x, 15-y, 15-z), mul(v, exchange(a)[15-i][x],
                                              exchange(b)[15-j][y], exchange(c)[15-k][z]))
    return plus


def table(kind):
    n = 126
    out = [[{} for j in range(n)] for i in range(n)]
    modules = {}
    for a in G:
        if kind == 153:
            modules[a] = module(A[a], w[a])
        elif kind == 154:
            modules[a] = ordinary(a)
        else:
            modules[a] = triangle_module(a)

    def idx(a, m):
        return 14+16*(a-1)+m

    for s, t0 in product(S, repeat=2):
        out[s][t0] = br[s][t0]
    for a in G:
        for i, s in product(W, S):
            for j, v in modules[a][s][i].items():
                out[s][idx(a, i)][idx(a, j)] = v
                out[idx(a, i)][s][idx(a, j)] = v
                out[idx(a, i)][idx(a, 15-j)][dual[s]] = v
    for a, b in combinations(G, 2):
        c = a ^ b
        if c < b:
            continue
        denom = sqrt[mul(u[a], u[b], u[c])]
        T = build_tensor(kind, a, b, modules)
        for (i, j, k), v in T.items():
            for e, h0, l, x, y, z in [(a, b, c, i, j, k), (b, c, a, j, k, i),
                                      (c, a, b, k, i, j)]:
                val = M[v][inv[denom]]
                out[idx(e, x)][idx(h0, y)][idx(l, 15-z)] = val
                out[idx(h0, y)][idx(e, x)][idx(l, 15-z)] = val
    return out


def check(kind):
    T = table(kind)
    n = range(len(T))
    assert all(not T[i][i] for i in n)
    assert all(T[i][j] == T[j][i] for i, j in combinations(n, 2))
    count = 0
    for i, j, k in combinations(n, 3):
        v = {}
        for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
            for s, x in T[a][b].items():
                axpy(v, T[s][c], x)
        assert not v, (kind, i, j, k, v)
        count += 1
    assert count == 325500
    print("Note", kind, "- alternating bracket, Jacobi triples:", count, flush=True)
    return T


def graded_derivations(T):
    # For every input j only the output indices in its own G-grade occur.
    grades = [range(14)] + [range(14+i*16, 30+i*16) for i in range(7)]
    group = {j: g for g, V in enumerate(grades) for j in V}
    rows = {}
    for i, j in combinations(range(len(T)), 2):
        eq = {s: {} for s in grades[group[i] ^ group[j]]}
        for k, v in T[i][j].items():
            for s, row in eq.items():
                add(row, (k, s), v)
        for a, b in ((i, j), (j, i)):
            for k in grades[group[a]]:
                for s, v in T[k][b].items():
                    add(eq[s], (a, k), v)
        for row in eq.values():
            while row:
                p = max(row)
                if p in rows:
                    axpy(row, rows[p], row[p])
                else:
                    rows[p] = {key: M[v][inv[row[p]]] for key, v in row.items()}
                    break
    unknown = sum(len(V)**2 for V in grades)
    return unknown, len(rows), unknown-len(rows)


if __name__ == "__main__":
    for kind, expected in [(153, 1967), (154, 1966), (155, 1965)]:
        T = check(kind)
        n, rank, dim0 = graded_derivations(T)
        assert n == 1988 and rank == expected
        print("Rank", rank, "dim Der_0 =", dim0, "dim Der =", 112+dim0, flush=True)
