"""Numerical checks for seven compatible sections in toral rank three.

Python >=3.10, standard library only. Run with assertions enabled.
All matrices and subspaces are over F_2. Bit m of a polynomial is the
coefficient of the square-free monomial encoded by the mask m.
The rank patterns are an incidence test, not a classification of algebras.
"""
from functools import reduce, cache
from operator import xor
from collections import Counter
from itertools import combinations, product, permutations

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


@cache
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


def model():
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

    assert len(B) == 118
    K, Z, R = {}, {}, {}
    for p in points:
        P = lines[p]
        Q = C + [v for a in P for v in X[a]]
        assert len(Q) == 54
        bmap = {a: min(P - {a}) for a in P}
        for a in P:
            b = bmap[a]
            K[p, a] = span(kernel(X[a], lambda x: row(a, b, x)))
            assert len(K[p, a]) == 16 - ranks[a, b]
            assert ranks[a, b] == ranks[a, a ^ b] == (8 if p == 7 else 4)
            assert all(not ((rho(square(x)) & b).bit_count() % 2) for x in K[p, a])

        def central_map(h):
            return sum(row(a, bmap[a], bracket(h, x)) << (16 * (16 * i + j))
                       for i, a in enumerate(sorted(P)) for j, x in enumerate(X[a]))

        Z[p] = span(kernel(C, central_map))
        R[p] = span(Z[p] + [v for a in P for v in K[p, a]])
        t = reduce(xor, (torus[i] for i in bits(p)))
        # Independent models of the radical: central line plus quartics,
        # or kernel of substitution in the four variables indexed by t.
        if p == 7:
            R0 = span([t] + [v for v in Q if degree(v) == 4])
        else:
            block = sum(bits(t))
            mask = sum(1 << m for m in range(256) if not m & block)
            R0 = span(kernel(Q, lambda v: v & mask))
        assert equal_spaces(R[p], R0)
        assert all(inside(v, R[p]) for v in brackets(Q, R[p]))
        assert all(inside(square(x), R[p]) for x in R[p])
        derived = brackets(R[p], R[p])
        assert not brackets(derived, derived)
        assert (len(R[p]), len(derived)) == ((28, 0) if p == 7 else (39, 15))
        print("normal", p, "rank", 8 if p == 7 else 4, "radical", len(R[p]),
              "zero component", len(Z[p]), "derived", len(derived))
        for a, b in permutations(P, 2):
            assert all(inside(v, K[p, a ^ b]) for v in brackets(K[p, a], X[b]))

    # Compare three kernels at every point.
    D = {}
    for a in points:
        p, q, r = sorted(lines[a])
        D[a] = meet(K[p, a], K[q, a])
        assert equal_spaces(D[a], meet(K[p, a], K[r, a]))
        assert equal_spaces(D[a], meet(K[q, a], K[r, a]))
        assert len(D[a]) == (8 if a in lines[7] else 10)
        assert all(not rho(square(v)) for v in D[a])
        assert all(not rho(v) for v in brackets(D[a], X[a]))
        print("point", a, "planes", (p, q, r), "common kernel", len(D[a]))
    pair_types = Counter()
    for p, q in combinations(points, 2):
        a, = lines[p] & lines[q]
        Zpq = meet(Z[p], Z[q])
        Ipq = meet(R[p], R[q])
        assert equal_spaces(Ipq, span(Zpq + D[a]))
        assert not any(rho(v) for v in Zpq)
        pair_types[(7 in (p, q), a in lines[7], len(Zpq), len(D[a]), len(Ipq))] += 1
    assert pair_types == {(False, False, 1, 10, 11): 12, (True, True, 2, 8, 10): 6,
                          (False, True, 1, 8, 9): 3}
    print("Pairs (contains 7, common point on plane 7, dim Z, dim D, dim I):")
    print(pair_types)
    triple_types = Counter()
    for p, q, r in combinations(points, 3):
        triple_types[(7 in (p, q, r), p ^ q == r, len(meet(meet(R[p],R[q]),R[r])))] += 1
    assert triple_types == {(False, False, 0): 16, (True, False, 1): 12,
                            (False, True, 11): 4, (True, True, 9): 3}
    print("Triples (contains 7, concurrent, dimension):", triple_types)

    # Eq. (10) on all ordered independent triples (a,b,u).
    count = 0
    for a, b, u in permutations(points, 3):
        if a ^ b == u:
            continue
        p, q, r = line(a, u), line(b, u), line(a ^ b, u)
        assert all(inside(v, K[r, a ^ b]) for v in brackets(K[p, a], K[q, b]))
        count += 1
    assert count == 168
    print("Ordered independent triples:", count)

    # The six-dimensional centralizer has nil subspace N0.
    assert all(inside(x, Z[7]) for x in N0)
    for p in points - {7}:
        t = reduce(xor, (torus[i] for i in bits(p)))
        assert inside(t, brackets(R[p], R[p]))
    dims = [sum(m.bit_count() == j for m in range(256))
            - len(span(delta(m) for m in range(256) if m.bit_count() == j))
            for j in (1, 3, 5, 7)]
    assert dims == [8, 48, 8, 0]
    print("Odd kernels of Delta:", dims)


points = set(range(1, 8))
lines = {p: {a for a in points if not (a & p).bit_count() % 2} for p in points}


def line(a, b):
    p, = lines[a] & lines[b]
    return p


def meet(A, B):
    def remainder(v):
        for x in sorted(B, reverse=True):
            v = min(v, v ^ x)
        return v
    return span(kernel(A, remainder))


def equal_spaces(A, B):
    return len(A) == len(B) == len(span(A+B))


def incidence():
    # Normal sets with no point on exactly one maximal line.
    families = Counter()
    for mask in range(1, 128):
        top = {j + 1 for j in bits(mask)}
        if any(len(top & lines[a]) == 1 for a in points):
            continue
        low = points - top
        assert all(p ^ q in low for p, q in combinations(low, 2))
        families[len(top)] += 1
    assert families == {4: 7, 6: 7, 7: 1}
    print("Possible maximum line sets by size:", families)


def support_masks():
    """Enumerate zero/nonzero incidence patterns, including incomplete lines."""
    choices = [[frozenset(), *({a} for a in sorted(lines[p])), lines[p]]
               for p in range(1, 8)]
    pre, post = Counter(), Counter()
    for data in product(*choices):
        if sum(map(len, data)) < 11:
            continue
        marked = (None,) + data
        seen = {a: {p for p in lines[a] if a in marked[p]} for a in points}
        if any(len(o) == 1 for o in seen.values()):
            continue
        neighbours = {a: set().union(*(marked[p] for p in lines[a])) - {a}
                      for a in points}
        if any(neighbours[a] <= lines[p] for a in points for p in points):
            continue
        full = {p for p in points if marked[p] == lines[p]}
        shape = (len(full), sum(len(x) == 1 for x in data))
        pre[shape] += 1
        # A zero at a on p, with two other positive marks at a,
        # gives equality of the two incidence ranks in (10).
        transports = [(line(b, u), b, line(a ^ b, u), a ^ b)
                      for p in points for a in lines[p] - marked[p] if seen[a]
                      for u in lines[p] - {a} for b in points - lines[p]]
        if any((b in marked[q]) != (c in marked[r])
               for q, b, r, c in transports):
            continue
        post[shape] += 1
        edges = {frozenset([q, r]) for q, b, r, c in transports
                 if q in full and r in full}
        # A zero third form forces the other two forms to be equal.
        edges.update(frozenset(lines[a] - {p}) for p in points
                     for a in lines[p] - marked[p] if (lines[a] - {p}) <= full)
        if len(full) == 4:
            lo = points - full
            assert reduce(xor, lo) == 0
            assert any(all(len(seen[a]) == 2 and len(lines[a] & full) == 2
                           for a in lines[p]) for p in full)
            assert len(edges) == 6
        if len(full) == 6:
            p, = points - full
            assert edges == {frozenset([q, p ^ q]) for q in full}
            # A strict largest rank at an external point would require
            # two different marks on the incomplete plane.
            for a in points - lines[p]:
                for q, r in combinations(lines[a], 2):
                    u, = lines[p] & lines[q]
                    v, = lines[p] & lines[r]
                    assert u != v and not {u, v} <= marked[p]
                    assert p ^ q in full and p ^ r in full
    print("Support masks before transport:", pre)
    print("Support masks after transport:", post)
    assert sum(pre.values()) == 281
    assert post == {(4, 3): 28, (6, 0): 7, (6, 1): 21, (7, 0): 1}


def row_bounds():
    from itertools import combinations_with_replacement
    values = []
    for n in (5, 6, 7):
        bounds = []
        for v in combinations_with_replacement(range(n), n):
            if sum(v) > 14 or (n >= 6 and v[-2] == n-1):
                continue
            bounds.append(3 + sum(1 << i for i in v)
                          + sum((1 << i) - 1 for i in v[:4]))
        values.append(max(bounds))
    assert values == [89, 87, 111]
    small = max(3 + sum((2 << i) - 1 for i in v)
                for v in combinations_with_replacement(range(5), 5)
                if sum(v) <= 6)
    assert small == 44
    print("Symbol bounds for n=5,6,7:", values, "six-arrow bound:", small)


if __name__ == "__main__":
    row_bounds()
    incidence()
    support_masks()
    model()
    print("All checks passed.")
