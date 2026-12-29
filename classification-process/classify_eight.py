"""Read the classification label from a Table8 presentation (notes 244-247).
Pure Python. Run python3 -B classify_eight.py from classification-process.
This does not assume that an ordinary isomorphism preserves a presentation.
"""
from collections import Counter
from eight_table import Table8
from eight_marked import model, labels, name


def rank(F, rows):
    """Dense rows over a finite field; no characteristic-zero operations."""
    pivots = {}
    for u in rows:
        a = list(u)
        for i in range(len(a)):
            if not a[i]:
                continue
            if i not in pivots:
                inv = F[a[i]].index(1)
                pivots[i] = [F[inv][t] for t in a]
                break
            a = [z ^ F[a[i]][w] for z,w in zip(a,pivots[i])]
    return len(pivots)


def classify(E):
    F = E.F
    h = E.s - 1
    basis = [1 << i for i in range(1, E.s)]
    sq = lambda v: [F[x][x] for x in v]
    add = lambda u,v: [a ^ b for a,b in zip(u,v)]
    X = [F[E.lam[i]][E.lam[i]^1] for i in basis]
    m = [E.mu[i] for i in basis]
    if not any(m):
        raise ValueError('This classification requires nonzero mu')
    a = next(i for i in basis if E.mu[i])
    e = [F[E.omega[a][i]][E.inv[E.mu[a]]] for i in basis]
    theta = [E.sigma[i]^F[E.mu[i]][v] for i,v in zip(basis,e)]
    delta = int(any(e))
    for j,u in zip(basis,e):
        for i,v in zip(basis,e):
            assert E.omega[i][j] == (F[E.mu[i]][u]^F[E.mu[j]][v])
    nu = [[E.nu[i][a] for i in basis] for a in range(4)]
    W = [X,m,*nu]
    if delta:
        W += [sq(m), add(sq(e),e)]
    b = rank(F,W)
    s = b-delta
    assert 1 <= s <= 4 and rank(F,W+[theta]) == b
    epsilon = 0
    if s == 4:
        cols = [X, nu[0], nu[2], theta] + ([sq(m)] if delta else [])
        epsilon = (rank(F,cols)-1) % 2

    J, dims, mark, ell = [], [0], m, None
    for j in range(1,h+1):
        J = W + [sq(v) for v in J]
        dims.append(rank(F,J))
        mark = e if delta else sq(mark)
        if ell is None and rank(F,J+[mark]) == dims[-1]:
            ell = j
        if dims[-1] == h:
            break
    assert dims[-1] == h
    widths = [v-u for u,v in zip(dims,dims[1:])]
    lengths = [sum(w>i for w in widths) for i in range(b)]
    if delta:
        lengths.remove(1)
    assert sum(lengths) == h-delta and ell in lengths
    return delta, tuple(lengths), ell, epsilon


def changed(E, axis, z):
    """Note 230 §3, then sigma -> sigma + z X. Swap the old and new axis."""
    F, x, m, nu = E.F, E.lam, E.mu, E.nu
    lam, mu, sigma, v = [], [], [], []
    def perm(i):
        if i & 1 and not (i & axis):
            return i ^ 1 ^ axis
        if i & axis and not (i & 1):
            return i ^ 1 ^ axis
        return i
    for u in E.P:
        i = perm(u)
        a = F[x[i]][E.inv[x[axis]]]
        lam.append(a)
        mu.append(m[i]^F[a][m[axis]])
        v.append([c^F[a][b] for b,c in zip(nu[axis],nu[i])])
        sigma.append(E.sigma[i] ^ F[a][E.omega[i][axis]] ^
                     F[F[a][a]][E.sigma[axis]] ^ F[z][F[a][a^1]])
    return Table8(F,lam,mu,v,sigma)


def verify():
    from eight_ranks import cases, witness
    from rank6_profiles import expected, new_witness
    old = {5: [(spec, witness(4,spec)) for spec in cases[4]],
           6: [(spec, new_witness(spec)) for spec in expected]}
    for n, items in old.items():
        seen = []
        for spec,E in items:
            key = classify(E)
            print(n, spec, name(key))
            seen.append(key)
        assert Counter(seen) == Counter(labels(n))
    changes = 0
    for n in range(4,9):
        counts = Counter()
        for key in labels(n):
            E = model(key)
            assert classify(E) == key
            counts[key[0]] += 1
            if n <= 7:
                for j in range(1,E.s):
                    assert classify(changed(E,1<<j,j+1)) == key
                    changes += 1
        print(n, dict(counts))
    print("axis changes checked",changes)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    verify()
