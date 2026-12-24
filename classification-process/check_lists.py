"""Checks for notes 137, 139, 140-143. No third-party dependencies.

In dimensions 63, 127 and 255 this checks all chains of subspaces over F4 and their
geometric labels. This is not a classification of forms over finite fields.
"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from collections import Counter


def parts(m, limit):
    for k in range(limit+1):
        for p in combinations_with_replacement(range(1, m+1), k):
            if sum(p) == m:
                yield p[::-1]


def matchings(indices):
    if not indices:
        yield ()
        return
    i, *others = indices
    for p in matchings(others):
        yield ((i, 100),)+p
    for k, j in enumerate(others):
        for p in matchings(others[:k]+others[k+1:]):
            yield ((i, j),)+p


@lru_cache(None)
def label_count(sizes, p, kind):
    indices = [i for i, size in enumerate(sizes) for _ in range(size)]
    count = 0
    for matching in {tuple(sorted(v)) for v in matchings(indices)}:
        rank = 2*sum(j != 100 for i, j in matching)
        if rank+2+2*kind < 2*max(0, len(indices)-1):
            continue
        choices = sorted({(i, j) for i, j in matching if i < j and j > p})
        # Increasing first and second coordinates are exactly antichains.
        for k in range(len(choices)+1):
            for subset in combinations(choices, k):
                if all(i < a and j < b for (i, j), (a, b) in zip(subset, subset[1:])):
                    count += 1
    return count


def type_I(n):
    answer = Counter()
    for kind in (0, 1):
        for p in parts(n-2-kind, 5+kind):
            mult = Counter(p)
            for marked, length in enumerate(mult):
                sizes = list(mult.values())
                sizes[marked] -= 1
                cut = marked
                if kind:
                    sizes.insert(marked+1, 1)
                    cut = len(sizes)-1
                answer[kind, p, length] = label_count(tuple(sizes), cut, kind)
    return answer


def type_II(n):
    return sum(1+len(set(p))+(len(p)==3)
               for a in range((n-3)//2+1) for p in parts(n-3-2*a, 3))


# Field F4 = F2[w]/(w^2+w+1), encoded by 0,1,w,w+1.
K = range(4)
M = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
sq = (0,1,3,2)


def axpy(x, a, y):
    return tuple(i ^ M[a][j] for i, j in zip(x, y, strict=True))


def span(vectors):
    basis = {}
    for v in vectors:
        for i in sorted(basis):
            v = axpy(v, v[i], basis[i])
        if not any(v):
            continue
        i = next(i for i, c in enumerate(v) if c)
        v = tuple(M[sq[v[i]]][c] for c in v)
        for j in list(basis):
            basis[j] = axpy(basis[j], basis[j][i], v)
        basis[i] = v
    return tuple(basis[i] for i in sorted(basis))


def subspaces(n):
    for r in range(n+1):
        for piv in combinations(range(n), r):
            positions = [(i, j) for i, h in enumerate(piv)
                         for j in range(h+1, n) if j not in piv]
            for data in product(K, repeat=len(positions)):
                rows = [[int(j == h) for j in range(n)] for h in piv]
                for (i, j), b in zip(positions, data):
                    rows[i][j] = b
                yield tuple(map(tuple, rows))


def phi(v):
    x, l, y, d = v
    return sq[x], sq[l], 0, 0


@lru_cache(None)
def children(space, size):
    out = []
    for U in subspaces(len(space)):
        rows = []
        for v in U:
            w = (0,)*4
            for b, x in zip(v, space):
                w = axpy(w, b, x)
            rows.append(w)
        T = span(rows)
        A = span(T+tuple(map(phi, T)))
        if len(space)-len(A) > size or span(space+A) != space:
            continue
        if any(d for x, l, y, d in T):
            continue
        if any(y for x, l, y, d in T) and not any(
            all(l == M[b][x] for x, l, y, d in space) for b in (0,1)):
            continue
        out.append(T)
    return tuple(out)


def flags(p):
    # For n=4,5,6 the rank filter is automatic (s<=1).
    assert sum(p) <= 4
    def tails(S, i):
        if i == max(p):
            if len(S) <= p.count(i):
                yield (S,)
        else:
            for T in children(S, p.count(i)):
                for tail in tails(T, i+1):
                    yield (S,)+tail
    for S in subspaces(4):
        if len(span((x, y) for x, l, y, d in S)) == 2:
            yield from tails(S, 1)


def transforms(flag):
    S2 = flag[1] if len(flag) > 1 else ()
    for c, delta, eta, nu in product((1,2,3), K, K, K):
        mu = M[c][sq[sq[delta] ^ delta]]
        def J(v):
            x,l,y,d = v
            return (x, l ^ M[delta][x] ^ M[eta][y], M[c][y],
                    M[c][d] ^ M[mu][y] ^ M[nu][x])
        # Direct commutation, without using the expanded version of (7).
        if any(J(phi(v)) != phi(J(v)) or J(v)[3] for v in S2):
            continue
        yield tuple(span(map(J, S)) for S in flag)


def geometric_key(flag):
    # The only extra identifications needed for F4 flags in these three
    # dimensions are in case C, S1={d=a*x+b*y}, where delta^2+delta=b^2
    # need not have an F4 root but always has a root over the closure.
    S = flag[0]
    if (len(S)==3 and (len(flag)==1 or not any(x or y for x,l,y,d in flag[1]))
            and len(span(S+((0,1,0,0),))) == 3):
        return "N0"
    return flag


def orbit_check(p):
    full = set(flags(p))
    unseen = set(full)
    orbits = set()
    while unseen:
        flag = min(unseen)
        orbit = set(transforms(flag))
        assert flag in orbit and orbit <= unseen
        unseen.difference_update(orbit)
        orbits.add(geometric_key(flag))
    return len(full), len(orbits)


if __name__ == "__main__":
    for n in range(4, 10):
        first, second = sum(type_I(n).values()), type_II(n)
        print(n, "type I", first, "type II", second)
        if n <= 6:
            assert (first, second) == {4:(5,2), 5:(14,5), 6:(33,10)}[n]
        if n == 5:
            print("I breakdown", dict(sorted(type_I(n).items())))
    expected = {(2,):1, (1,1):len(K), (3,):1,
                (2,1):3+len(K)+len(K)*(len(K)//2-1), (1,1,1):3+len(K)}
    q = len(K)
    expected.update({(4,):1, (3,1):expected[2,1], (2,2):2,
                     (2,1,1):7+2*q+q*(q//2)+(q//2-1), (1,1,1,1):4+q})
    # Count before adding the second orientation of M0 at n=6.
    for p, count in expected.items():
        total, result = orbit_check(p)
        print("III partition", p, "F4 flags", total, "geometric labels", result)
        assert result == count

