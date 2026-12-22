'Checks for P3: graph and height bounds, L_*, cocycles and their ranks.\n\nPython >= 3.10, standard library only. Run with assertions enabled.\nAll row reductions are over F_2. The mathematical reduction from an\nalgebraic closure to the tested cases is in the accompanying note.\nMonomials are 8-bit masks, polynomials are bitsets of monomials.\nBit i in a matrix row is column i. No files are read or written.\n'
from functools import reduce
from operator import and_, or_
from math import comb
from collections import Counter
from itertools import product, combinations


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


def graph_and_height_checks():
    edges = [2**i + 2**j for i,j in combinations(range(8),2)]
    up = {e: sum(1<<i for i in range(256) if (e&i)==e) for e in edges}
    counts = Counter()
    for graph in combinations(edges,5):
        if not reduce(and_,graph):
            counts[256-reduce(or_,(up[e] for e in graph)).bit_count()] += 1
    assert max(counts)==104
    assert sum(counts.values())==comb(28,5)-8*comb(7,5)
    print("Graphs with no common endpoint:",sum(counts.values()),"maximum:",max(counts))
    assert [(m,r) for r in range(9) for m in range(1,min(r,8-r)+1)
            if m*2**r>=119]==[(2,6),(1,7)]
    data=[((7,),(4,),113),((5,1),(3,1),32),((4,2),(3,1),36),((3,3),(2,2),40)]
    for heights, sizes, loss in data:
        assert sum(sizes)==4
        assert min((2**h-2**s+1)*2**(sum(heights)-h) for h,s in zip(heights,sizes))==loss
    print("Missing-monomial costs:", [row[2] for row in data])

graph_and_height_checks()
B = [b for b in span(map(delta, range(256))) if 1 <= degree(b) <= 5]
B.sort(key=degree)
n = len(B)
pairs = list(combinations(range(n), 2))
P = {p: i for i, p in enumerate(pairs)}
P.update({(b, a): i for i, (a, b) in enumerate(pairs)})
S = {x.bit_length(): (x, i) for i, x in enumerate(B)}


def vec(f):
    """Coordinates in the pivot basis of im(delta), degrees 1 through 5."""
    out = []
    while f:
        b, i = S[f.bit_length()]
        f ^= b
        out.append(i)
    return out

M = {(i, j): vec(bracket(B[i], B[j])) for i, j in pairs}
assert n == 118 and Counter(map(degree, B)) == {1: 8, 2: 27, 3: 48, 4: 27, 5: 8}
assert len(span([bracket(B[i], B[j]) for i, j in pairs])) == n
for x in B:
    vec(square(x))
print('L_* has dimension', n, 'and is perfect and closed under squares.')


# One equation per unordered triple. In characteristic two all three
# signs are +. Triples with repeated indices give the zero equation.


def term(i, j, k):
    return sum((1 << P[p, k] for p in M[i, j] if p != k))


def trirels():
    for i, j, k in combinations(range(n), 3):
        yield (term(i, j, k) ^ term(i, k, j) ^ term(j, k, i))

s = span(trirels())
R = {x.bit_length() - 1: x for x in s}
F = [p for p in range(len(pairs)) if p not in R]


def wt(p):
    return sum((degree(B[j]) for j in pairs[p]))

assert len(pairs) == 6903 and len(R) == 6759 and (len(F) == 144)
assert Counter(map(wt, F)) == {2: 1, 3: 8, 4: 43, 5: 48, 6: 36, 7: 8}
print('Equations:', comb(n, 3), 'rank:', len(R), 'Z^2:', len(F), 'H^2:', len(F) - n)
print('Dimensions by total input degree:', sorted(Counter(map(wt, F)).items()))


def w(i):
    m = next(bits(B[i]))
    return tuple(((m >> 2 * j & 1) - (m >> 2 * j + 1 & 1) for j in range(4)))


def ww(p):
    i, j = pairs[p]
    return tuple((a + b for a, b in zip(w(i), w(j))))


def sym(c):
    return [sum((1 << j for j in range(n) if i != j and c >> P[i, j] & 1)) for i in range(n)]


def rr(c):
    return len(span(sym(c)))


def basis(p):
    """Solve the triangular cocycle system with only free coordinate p set."""
    v = 1 << p
    for i in sorted(R):
        if (v & R[i]).bit_count() % 2:
            v |= 1 << i
    return v


def validate(c):
    assert all(((c & r).bit_count() % 2 == 0 for r in s))


def coefficient(mask):
    return sum((1 << p for p, (i, j) in enumerate(pairs) if (bracket(B[i], B[j]) & mask).bit_count() % 2))


# A coboundary is obtained from the bracket MODULO constants.
b0 = sum((1 << p for p, (i, j) in enumerate(pairs) if poisson(B[i], B[j]) & 1))
validate(b0)
assert rr(b0) == 8
masks = [1 << m for m in (1, 5, 21, 53, 61)] + [1 << 15 ^ 1 << 240]
exact = [coefficient(mask) for mask in masks]
for v in exact:
    validate(v)
assert list(map(rr, exact)) == [14, 22, 26, 44, 54, 64]
print('Poisson constant:', rr(b0), 'exact representatives:', list(map(rr, exact)))


# Integer weights for the algebraic torus x_i -> t_i x_i, y_i -> t_i^{-1} y_i.
# They are not reduced modulo two.
for i, f in enumerate(B):
    for m in bits(f):
        assert tuple(((m >> 2 * j & 1) - (m >> 2 * j + 1 & 1) for j in range(4))) == w(i)
for row in s:
    assert len({(wt(p), ww(p)) for p in bits(row)}) == 1


def shape(p):
    return tuple(sorted(map(abs, ww(p)), reverse=True))

ranks = {(4, (1, 1, 1, 1)): 14, (4, (1, 1, 0, 0)): 22, (6, (2, 0, 0, 0)): 28, (6, (1, 1, 0, 0)): 44}
seen = Counter()
for p in F:
    if wt(p) not in (4, 6) or not any(ww(p)):
        continue
    label = (wt(p), shape(p))
    seen[label] += 1
    v = basis(p)
    validate(v)
    assert rr(v) == ranks[label]
    assert sum((wt(q) == wt(p) and ww(q) == ww(p) for q in F)) == 1
assert sorted(seen.values()) == [8, 16, 24, 24]
for label in sorted(seen):
    print('Degree, weight type:', label, 'count:', seen[label], 'rank:', ranks[label])


# Ranks of the linear maps taking zero-weight cocycles to nonzero
# weight components after a symplectic shear. Matrix ranks and
# dimensions of their kernels are unchanged by scalar extension.


def trans(i, j, z):
    """Apply x_i -> x_i+x_j and y_j -> y_j+y_i to polynomial z."""
    v = 0
    for m in bits(z):
        terms = 1 << 0
        for b in bits(m):
            vv = 1 << (1 << b)
            if b == 2 * i:
                vv ^= 1 << (1 << 2 * j)
            if b == 2 * j + 1:
                vv ^= 1 << (1 << 2 * i + 1)
            terms = mul(terms, vv)
        v ^= terms
    return v


def pairtest(d):
    mat0 = [basis(p) for p in F if wt(p) == d and ww(p) == (0, 0, 0, 0)]
    Lst = []
    for i, j in combinations(range(4), 2):
        C = [vec(trans(i, j, f)) for f in B]
        for p, (x, y) in enumerate(pairs):
            if wt(p) != d or not any(ww(p)):
                continue
            row = 0
            for a, b in product(C[x], C[y]):
                if a != b:
                    row ^= 1 << P[a, b]
            v = sum(((z & row).bit_count() % 2 << col for col, z in enumerate(mat0)))
            if v:
                Lst.append(v)
    assert (len(mat0), len(span(Lst))) == {4: (3, 3), 6: (4, 3)}[d]
    print('Zero weight, degree', d, 'dimension', len(mat0), 'rank of shear equations:', len(span(Lst)))
    if d == 6:
        v = 0
        for m in mat0:
            v ^= m
        assert v == exact[-1] and rr(v) == 64
        assert all((row.bit_count() % 2 == 0 for row in Lst))
        print('Remaining line has rank', rr(v))

for degree_sum in (4, 6):
    pairtest(degree_sum)
print('All finite checks passed.')
