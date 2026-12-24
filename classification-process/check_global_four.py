"""Independent Jacobi and square tests for the tables reconstructed in notes 105-108."""
from itertools import combinations
from global_four import T, sq, at, dot, compose, plus, example, Lift, total


def double(L, x, y, z, acc):
    j = y[0] ^ z[0]
    terms = L.table[y, z]
    if j == 0:
        acc[x[1]] ^= total(c for t, c in terms if x[0] & (1 << t))
    else:
        for t, c in terms:
            for r, v in L.table[x, (j, t)]:
                acc[r] ^= T[c][v]


def check(L):
    n = L.n
    B = L.base
    rows = 0
    for x, y, z in combinations(L.basis, 3):
        acc = [0]*max(n, 4)
        double(L, x, y, z, acc)
        double(L, y, z, x, acc)
        double(L, z, x, y, acc)
        assert not any(acc), (x, y, z, acc)
        rows += 1
    for x in L.basis:
        i, s = x
        for y in L.basis:
            j, t = y
            acc = [0]*max(n, 4)
            double(L, x, x, y, acc)
            u = at(B.t[i], j)
            expected = (0, sq[at(B.h[i], j)], sq[u] ^ u,
                        sq[at(B.z[i], j)] ^ at(L.R[i], j))[s]
            acc[t] ^= expected
            assert not any(acc), (x, y, acc)
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for n in (4, 5):
        for mode in range(3):
            D = example(n, mode)
            for i, j, l in combinations(D.V, 3):
                if l == i ^ j:
                    continue
                d = D.d(i, j, l)
                assert dot(D.forms[2], d)
                assert bool(dot(D.forms[3], d)) == bool(mode)
            for row in D.equations():
                for col in zip(*D.changes()):
                    value = ()
                    for r, c in zip(row, col):
                        value = plus(value, compose(r, c))
                    assert not value
            pars = D.parameters()
            a, b, X = pars
            count = D.size-len(a)-len(b)
            assert not any(len(poly) > 1 for poly in b)
            assert count == 3*(n-3) - int(mode != 0)
            for tag in (0, 1):
                vals = [0]*len(b) + [tag * (15+j) for j in range(count)]
                data = D.representative(pars, vals)
                assert any(data) == bool(tag)
                rows = check(Lift(D, data))
                print(n, mode, "free", count, "sample", tag, "triples", rows, flush=True)

    # A full set of triple restrictions, but now with a two-point choice.
    from global_four import Data, root, evaluate
    h = (1, 2, 4, 8, 16)
    k = tuple(sq[x] for x in h)
    z = tuple(root[x] for x in h)
    q = (9, 171, 113, 162, 109)
    D = Data(h, k, z, q)
    triples = {D.d(i, j, l) for i, j, l in combinations(D.V, 3) if l != i ^ j}
    assert len(triples) == 155
    assert all(dot(q, d) and dot(z, d) for d in triples)
    pars = D.parameters()
    a, b, X = pars
    assert len(a) == 15 and len(b) == 10 and D.size == 30
    assert [poly for poly in b if len(poly) != 1] == [(121, 165)]
    assert b[-1] == (121, 165)
    roots = [x for x in range(256) if not evaluate(b[-1], x)]
    assert roots == [0, 143]
    for choice in roots:
        data = D.representative(pars, [0]*9+[choice]+[0]*5)
        assert any(data) == bool(choice)
        rows = check(Lift(D, data))
        print("rank 5, free 5, discrete", choice, "triples", rows, flush=True)
