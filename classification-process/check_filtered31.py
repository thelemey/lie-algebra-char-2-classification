#!/usr/bin/env python3
"""Note 83. Exact filtered rigidity at n=m=3, d=4, r=2.

Each bit vector is over F_2. The degree-two monomials in the first
obstruction are separate columns; the parameters are not Boolean.
"""
from itertools import combinations
from check_exterior import basis, bits, bracket, contract, mul, rank, vector, xor

if not __debug__:
    raise RuntimeError("Run without -O")


def init(size):
    global pairs, pos, mu, C, R, wt, deg, blocks, triples
    zero = [vector(1 << j) for j in range(3)] + ([128] if size == 32 else [])
    bases = [zero] + [basis(3, a) for a in range(1, 8)]
    pairs = [(a, p) for a, block in enumerate(bases) for p in block]
    assert len(pairs) == size
    R = range(size)
    wt = [a for a, p in pairs]
    deg = [next(bits(p)).bit_count()-1 for a, p in pairs]
    blocks = {(a, d): tuple(i for i in R if wt[i] == a and deg[i] == d)
              for a in range(8) for d in range(-1, 3)}
    triples = list(combinations(R, 3))

    # Coordinate dictionaries in the graded algebra and in the graph model.
    pos, graph, lifted = {}, {}, []
    offset = 0
    for a, block in enumerate(bases):
        z = vector(a & -a)
        actual = [p if next(bits(p)).bit_count() % 2 else p ^ mul(z, p) for p in block]
        lifted.extend(actual)
        for mask in range(1 << len(block)):
            pos[a, xor(block[t] for t in bits(mask))] = mask << offset
            graph[a, xor(actual[t] for t in bits(mask))] = mask << offset
        offset += len(block)
    mu = [[pos[a ^ b, contract(a ^ b, mul(p, q))] for b, q in pairs] for a, p in pairs]
    C = [[0] * size for _ in R]
    for i, j in combinations(R, 2):
        a, b = wt[i], wt[j]
        p, q = lifted[i], lifted[j]
        val = graph[a ^ b, mul(contract(b, p), q) ^ mul(p, contract(a, q))]
        for t in bits(val ^ mu[i][j]):
            h = deg[t] - deg[i] - deg[j]
            assert h > 0
            if h == 1:
                C[i][j] ^= 1 << t
        C[j][i] = C[i][j]


def space(h):
    one = [(i, j) for i in R for j in blocks.get((wt[i], deg[i]+h), ())]
    slots = [[blocks.get((wt[i]^wt[j], deg[i]+deg[j]+h), ()) for j in R] for i in R]
    two = [(i, j, k) for i, j in combinations(R, 2) for k in slots[i][j]]
    index = {t: v for v, t in enumerate(two)}
    index.update({(j, i, k): v for (i, j, k), v in list(index.items())})
    boundaries = []
    for i, p in one:
        u = 0
        for j in R:
            if j != i:
                for k in bits(mu[p][j]):
                    u ^= 1 << index[i, j, k]
        for j, k in combinations(R, 2):
            if mu[j][k] >> i & 1:
                u ^= 1 << index[j, k, p]
        boundaries.append(u)
    return two, index, slots, boundaries


def rows_for(h, index, slots, columns=()):
    for i, j, l in triples:
        target = blocks.get((wt[i]^wt[j]^wt[l], deg[i]+deg[j]+deg[l]+h))
        if not target:
            continue
        rows = dict.fromkeys(target, 0)
        for a, b, c in ((i, j, l), (j, l, i), (l, i, j)):
            for p in slots[a][b]:
                for k in bits(mu[p][c]):
                    rows[k] ^= 1 << index[a, b, p]
            for p in bits(mu[a][b]):
                if p != c:
                    for k in target:
                        rows[k] ^= 1 << index[p, c, k]
            for t, terms in columns:
                for x, y in terms:
                    for p in bits(x[a][b]):
                        for k in bits(y[p][c]):
                            rows[k] ^= 1 << t
        yield from rows.values()


def echelon(rows):
    pivots = {}
    for v in rows:
        while v:
            p = v.bit_length()-1
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return pivots


def constraints(two, idx, slots):
    # Fixed projections [u_i,v_i] in the zero-weight component of degree 0.
    for t, (_, _, k) in enumerate(two):
        if not wt[k] and deg[k] == 0:
            yield 1 << t
    # The degree -1 component of (ad u)^2 on other nonzero weights is zero.
    for a in range(1, 8):
        u = pos[a, 1].bit_length() - 1
        for x in R:
            if wt[x] in (0, a):
                continue
            for y in blocks.get((wt[x], deg[x]-1), ()):
                yield (xor(1 << idx[u, x, t] for t in slots[u][x] if mu[u][t] >> y & 1)
                       ^ xor(1 << idx[u, t, y] for t in bits(mu[u][x]) if t != u))


def quotient(h):
    two, idx, slots, bb = space(h)
    rows = list(rows_for(h, idx, slots))
    if h == 1:
        rows.extend(constraints(two, idx, slots))
    assert all(not ((b & r).bit_count() % 2) for b in bb for r in rows)
    bpi = echelon(bb)
    pivots = echelon(rows + [1 << t for t in bpi])
    out = []
    for t in range(len(two)):
        if t in pivots:
            continue
        x = 1 << t
        for k, r in sorted(pivots.items()):
            if (x & r).bit_count() % 2:
                x |= 1 << k
        matrix = [[0]*len(R) for _ in R]
        for s in bits(x):
            i, j, k = two[s]
            matrix[i][j] ^= 1 << k
            matrix[j][i] ^= 1 << k
        out.append(matrix)
    return out, (len(two), rank(rows), len(bpi), len(out))


def obstruction(h, reps):
    two, idx, slots, _ = space(h+1)
    terms = []
    if h == 1:
        for i, u in enumerate(reps):
            terms.append([(u, u)])
            for v in reps[:i]:
                terms.append([(u, v), (v, u)])
    split = len(two) + len(terms)
    terms.extend([[(u, C), (C, u)] for u in reps])
    rows = list(rows_for(h+1, idx, slots, list(enumerate(terms, len(two)))))
    return rank(r & ((1 << split)-1) for r in rows), rank(rows)


def changes():
    _, idx, _, bb = space(2)
    linear, quadratic = [], []
    for z in (3, 5, 6):
        d = [pos[a, mul(contract(a, 1 << z), p)] for a, p in pairs]
        v = w = 0
        for i, j in combinations(R, 2):
            assert xor(d[r] for r in bits(mu[i][j])) == (
                xor(mu[r][j] for r in bits(d[i])) ^ xor(mu[i][r] for r in bits(d[j])))
            value = (xor(d[r] for r in bits(C[i][j]))
                     ^ xor(C[r][j] for r in bits(d[i])) ^ xor(C[i][r] for r in bits(d[j])))
            for k in bits(value):
                v ^= 1 << idx[i, j, k]
            for k in bits(bracket(mu, d[i], d[j])):
                w ^= 1 << idx[i, j, k]
        linear.append(v)
        quadratic.append(w)
    return (rank(bb), rank(bb+linear), rank(bb+[v ^ w for v, w in zip(linear, quadratic)]))


def check(size):
    init(size)
    for h in (1, 2, 3):
        reps, counts = quotient(h)
        ranks = obstruction(h, reps)
        remain = len(reps) - (ranks[1]-ranks[0])
        print(size, h, "C2 equations boundaries quotient", counts, "ranks", ranks, "left", remain)
        assert remain == (3 if h == 2 else 0)
    assert not space(4)[0]
    b, v, w = changes()
    assert v == b+3 and w == b
    print(size, "changes", b, v, w)


if __name__ == "__main__":
    check(31)
    check(32)
