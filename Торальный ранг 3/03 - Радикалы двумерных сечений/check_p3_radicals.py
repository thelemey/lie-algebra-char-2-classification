"""Finite checks for the note on two-sections in characteristic two.

Python 3.10+, standard library only. Run without -O. All matrix ranks
are over GF(2); no enumeration of points over an algebraic closure.
A vector is an int. For the Hamiltonian model its bit m denotes the
coefficient of the square-free monomial with set of variables m.
The PBW calculation below uses a different, local bit encoding.
"""
from functools import cache
from collections import Counter
from itertools import product, combinations, combinations_with_replacement

def bits(x):
    while x:
        b = x & -x
        yield (b.bit_length() - 1)
        x ^= b


def span(vectors):
    """Gaussian elimination using the highest set bit as pivot."""
    basis = {}
    for v in vectors:
        while v:
            i = v.bit_length() - 1
            if i not in basis:
                basis[i] = v
                break
            v ^= basis[i]
    return list(basis.values())


def delta(m):
    return sum((1 << (m ^ p) for p in (3, 12, 48, 192) if m & p == p))


def deriv(f, i):
    return sum((1 << (m ^ 1 << i) for m in bits(f) if m >> i & 1))


def mul(f, g):
    v = 0
    for m in bits(f):
        for n in bits(g):
            if not m & n:
                v ^= 1 << (m | n)
    return v


def poisson(f, g):
    v = 0
    for i in range(8):
        v ^= mul(deriv(f, i), deriv(g, i ^ 1))
    return v


def bracket(f, g):
    return poisson(f, g) & ~1


def square(f):
    v = 0
    for i in range(0, 8, 2):
        v ^= mul(deriv(f, i), deriv(f, i + 1))
    return v & ~1


def degree(f):
    ds = {m.bit_count() for m in bits(f)}
    assert len(ds) == 1
    return ds.pop()

if not __debug__:
    raise RuntimeError('Run without -O so all checks are active')

def symbol_bound():
    # c is the decreasing sequence of incoming arrow counts in 8 rows.
    patterns = [p[::-1] for p in combinations_with_replacement(range(7), 8)
                if sum(p) == 12 and p[-2:] != (6, 6)]

    def bound(c):
        return 3 + sum(1 << a for a in c) + sum((1 << a) - 1 for a in c[3:])

    print("Maximum dimension bound over all row counts:", max(map(bound, patterns)))
    assert max(map(bound, patterns)) == 106
    dims = [sum(m.bit_count() == j for m in range(256))
            - len(span(delta(m) for m in range(256) if m.bit_count() == j))
            for j in range(1, 9)]
    assert dims == [8, 27, 48, 43, 8, 1, 0, 0]
    print("Dimensions of ker Delta, degrees 1..8:", dims)


def simple_weights(n, lam):
    """Weights of a simple restricted sl_n module.

    A pair (i,j) means E_ij for i != j and H_i = E_ii + E_{i+1,i+1}
    for i == j. In the PBW basis bit r of m means the r-th negative
    root vector occurs. The dual orbit of the top coefficient has the
    dimension and weight multiplicities of the simple quotient.
    """
    neg = [(i, j) for i in range(n) for j in range(i)]
    index = {x: j for j, x in enumerate(neg)}
    size = 1 << len(neg)
    h = [(i, i) for i in range(n - 1)]
    gens = neg + h + [(j, i) for i, j in neg]

    def comm(x, y):
        i, j = x
        a, b = y  # always negative
        if i == j:
            if (a in (i, i + 1)) ^ (b in (i, i + 1)):
                yield y
        elif j == a and b == i:
            yield from h[min(i, j):max(i, j)]
        else:
            if j == a:
                yield (i, b)
            if b == i:
                yield (a, j)

    @cache
    def act(x, m):
        if not m:
            i, j = x
            if i == j:
                return lam[i]
            return 0 if i < j else 1 << (1 << index[x])
        r = next(bits(m))
        if x in index and index[x] <= r:
            return 0 if index[x] == r else 1 << (m | (1 << index[x]))
        y = neg[r]
        rest = m ^ (1 << r)
        value = 0
        for z in comm(x, y):
            value ^= act(z, rest)
        for w in bits(act(x, rest)):
            value ^= act(y, w)
        return value

    mats = {x: [act(x, m) for m in range(size)] for x in gens}
    # Check Lie brackets, restricted squares and the central relation.
    def apply(x, v):
        value = 0
        for m in bits(v):
            value ^= mats[x][m]
        return value

    for m in range(size):
        if n == 4:
            assert act(h[0], m) == act(h[2], m)
        for x in gens:
            assert apply(x, act(x, m)) == (act(x, m) if x in h else 0)
            for y in neg:
                v = apply(x, act(y, m)) ^ apply(y, act(x, m))
                for z in comm(x, y):
                    v ^= act(z, m)
                assert v == 0
    dual = [1]
    while True:
        new = span(dual + [sum(((v & r).bit_count() % 2) << j
                               for j, v in enumerate(mat))
                           for r in dual for mat in mats.values()])
        if len(new) == len(dual):
            break
        dual = new
    def weight(m):
        return sum(bool(act(z, m)) << j for j, z in enumerate(h[:2]))
    mult = [0] * 4
    for v in dual:
        w, = {weight(m) for m in bits(v)}
        mult[w] += 1
    return tuple(mult)


def pbw():
    for n in (3, 4):
        for a, b in product(range(2), repeat=2):
            lam = (a, b) if n == 3 else (a, b, a)
            w = simple_weights(n, lam)
            print(f"n={n}, highest weight {lam}: multiplicities {w}, dim={sum(w)}")
            assert w[1] == w[2] == w[3]
            expected = {3: [1, 3, 3, 8], 4: [1, 6, 14, 64]}
            assert sum(w) == expected[n][2*a+b]



def inside(v, base):
    for x in sorted(base, reverse=True):
        v = min(v, v ^ x)
    return not v


def kernel(base, fun):
    pivots = {}
    for v in base:
        a = fun(v)
        while a and a.bit_length() in pivots:
            b, w = pivots[a.bit_length()]
            a ^= b
            v ^= w
        if a:
            pivots[a.bit_length()] = a, v
        else:
            yield v


def brackets(A, B):
    return span(bracket(a, b) for a in A for b in B)


def forms(Q, W):
    """Solve (ad q)^t B + B(ad q)=0 for alternating B on W."""
    n = len(W)
    pivots = {w.bit_length(): (i, w) for i, w in enumerate(W)}

    def coords(v):
        while v:
            j, w = pivots[v.bit_length()]
            v ^= w
            yield j

    pairs = list(combinations(range(n), 2))
    terms = [[0] * n for _ in W]
    for r, (i, j) in enumerate(pairs):
        terms[i][j] = terms[j][i] = 1 << r

    def equations():
        for q in Q:
            rows = [list(coords(bracket(q, w))) for w in W]
            for i, j in pairs:
                equation = 0
                for a in rows[i]:
                    equation ^= terms[a][j]
                for a in rows[j]:
                    equation ^= terms[a][i]
                yield equation

    triangular = {v.bit_length() - 1: v for v in span(equations())}
    free = sorted(set(range(len(pairs))) - triangular.keys())
    ranks = []
    for r in free:
        v = 1 << r
        for j in sorted(triangular):
            if (v & triangular[j]).bit_count() % 2:
                v |= 1 << j
        weights = {degree(W[pairs[b][0]]) + degree(W[pairs[b][1]]) for b in bits(v)}
        assert weights == ({2} if len(free) == 2 and not ranks else {6})
        ranks.append(len(span(sum((int(bool(v & a)) << j)
                                  for j, a in enumerate(row)) for row in terms)))
    return ranks


def sections():
    B = [v for v in span(map(delta, range(256))) if 1 <= degree(v) <= 5]
    assert len(B) == 118
    slots = [3, 12, 48, 192]
    for subset in list(combinations(slots, 2)) + [tuple(slots)]:
        t = sum(1 << p for p in subset)
        Q = [x for x in B if not bracket(t, x)]
        W = [x for x in B if bracket(t, x)]
        assert (len(Q), len(W)) == (54, 64)
        assert all(bracket(t, x) == x for x in W)
        if len(subset) == 2:
            block = sum(subset)
            mask = sum(1 << m for m in range(256) if not m & block)
            R = list(kernel(Q, lambda x: x & mask))
            assert len(R) == 39 and len(span(x & mask for x in Q)) == 15
            D = brackets(R, R)
            assert len(D) == 15 and inside(t, D) and not brackets(D, D)
            assert all((bracket(a, b) & mask) == bracket(a & mask, b & mask)
                       for a, b in combinations(Q, 2))
        else:
            N = [x for x in Q if degree(x) == 4]
            R = N + [t]
            assert len(N) == 27 and not brackets(R, R)
            assert all(not square(v) for v in N)
            U = brackets(N, W)
            assert len(U) == 56 and all(inside(x, U) for x in W if degree(x) > 1)
            assert not brackets(N, brackets(N, U))
            # The constant Poisson bracket on W factors through W/U.
            assert all(not (poisson(x, w) & 1) for x, w in product(U, W))
            assert len(span(sum((poisson(x, y) & 1) << j for j, y in enumerate(W))
                            for x in W)) == 8
        assert len(span(R + brackets(Q, R))) == len(R)
        assert all(inside(square(x), span(R)) for x in R)
        ranks = forms(Q, W)
        assert ranks == ([64] if len(subset) == 2 else [8, 64])
        print(f"t blocks={subset}, rad={len(R)}, [rad,rad]={len(brackets(R, R))},",
              "invariant alternating basis ranks:", ranks)



def root_test():
    """Page 17. T has basis t_i + t_4 for i=1,2,3.
    Projection rho keeps just the diagonal degree-two terms.
    A root with binary label a evaluates on the i-th basis vector
    as the i-th bit of a. A plane is named by its normal t.
    """
    B = [v for v in span(map(delta, range(256))) if 1 <= degree(v) <= 5]
    torus = [(1 << m) ^ (1 << 192) for m in (3, 12, 48)]

    def weight(x):
        return sum(bool(bracket(x, t)) << j for j, t in enumerate(torus))

    X = {a: [x for x in B if weight(x) == a] for a in range(8)}
    C = X[0]
    assert len(C) == 6 and all(len(X[a]) == 16 for a in range(1, 8))
    N0 = [x for x in C if degree(x) > 2]
    assert len(N0) == 3 and not brackets(C, C)
    assert all(not square(x) for x in N0)

    def rho(z):
        return sum(((z >> m) & 1) << j for j, m in enumerate((3, 12, 48)))

    def row(a, b, x):
        return sum(((rho(bracket(x, y)) & b).bit_count() % 2) << j
                   for j, y in enumerate(X[a]))

    ranks = {(a, b): len(span(row(a, b, x) for x in X[a]))
             for a in range(1, 8) for b in range(1, 8) if b != a}
    good = []
    for t in range(1, 8):
        P = {a for a in range(1, 8) if (a & t).bit_count() % 2 == 0}
        if not all(r == (8 if b in P else 4) for (a, b), r in ranks.items() if a in P):
            continue
        good.append(t)
        for a in P:
            b = min(P - {a})
            K = span(kernel(X[a], lambda x: row(a, b, x)))
            assert len(K) == 8
            assert all(inside(y, K) for y in brackets(N0, X[a]))
            assert all(inside(y, N0) for y in brackets(K, X[a]))
            assert all(inside(square(y), N0) for y in K)
    assert good == [7]
    print("Planes passing (12), normal in the toral basis:", good)
    print("All inclusions (13) hold for this plane.")



if __name__ == "__main__":
    symbol_bound()
    pbw()
    sections()
    root_test()
    print("All checks passed.")

