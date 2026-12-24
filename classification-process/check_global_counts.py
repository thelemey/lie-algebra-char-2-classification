"""Counts in note 118. Partitions, membership in both flags, and a nonzero lift."""
from check_global_growth import designs, test_design, parts, basis8, invariant8
from check_global_switch import square, check_cubics
from global_four import Data, dot, T, Lift


def count(n):
    p = sum(len(set(b)) for b in parts(n+2, 5))
    q = len(list(parts(n, 3)))
    r = sum(len(set(b))**2 + sum(b.count(t) > 1 for t in set(b)) for b in parts(n, 4))
    return p, q, r


def extra():
    h = [tuple(1 << i for i in range(6))]
    for j in range(5):
        h.append(square(h[-1]))
    assert len(basis8(h)) == 6
    D = Data(h[1], h[2], h[0], (0,)*6)
    # First three rows arise from consecutive Frobenius powers,
    # hence have rank 3 on every independent binary triple.
    M = [T[h[2][i]][dot(h[4], D.K[t-2])] ^ T[h[3][i]][dot(h[5], D.K[t-2])]
         for i, t in D.Midx]
    data = [0]*len(D.pairs)+M
    check_cubics(D, data)
    sig = invariant8(Lift(D, data))
    assert sig == (0, (3, 3), (6, 6), (6, 6))
    return 0, ((3, 3),)+((6, 6),)*5, ((6, 6),)*6


def check_small(n):
    found = {}
    for key, b, zpos, cut in designs(n):
        result = test_design(n, key, b, zpos, cut)
        assert result not in found, (key, found.get(result))
        found[result] = key
    if n == 6:
        sig = extra()
        assert sig not in found
        found[sig] = "nonzero M"
    assert count(n) == tuple(sum(k[0] == m for k in found) for m in range(3))
    print("verified distinct", n, len(found))


if __name__ == "__main__":
    for n in range(4, 7):
        check_small(n)
    for n in range(4, 17):
        c = count(n)
        print(n, *c, sum(c))
