"""Check the exact input of SixFiltration.simple on both S and its associated graded."""
from itertools import combinations

from check_six_action import check as check_action
from grading59 import F, S, P, br, pre, table, rank, bracket0, addto, Rows

TESTS = [(0, 3, 1, 6), (1, 3, 2, 15), (1, 4, 3, 16), (1, 5, 4, 15), (3, 4, 5, 6)]
DIMS = [59, 58, 52, 37, 21, 6, 0]


def check_filtered():
    # Rebuild F_0 directly in P, without assuming that N(D) equals N(P).
    stages = [S, P]
    for _ in range(5):
        U = stages[-1]
        stages.append(pre(U, U, P))
    for U, V, n in zip(stages, F, DIMS, strict=True):
        assert len(U) == rank(U) == rank(U + V) == n
    for i, j, r, expected in TESTS:
        tail = stages[r + 1]
        assert rank(br(stages[i], stages[j]) + tail) - len(tail) == expected
    print("S: recursive dimensions and five filtered ranks agree")


def check_graded():
    A = table()
    for i in range(59):
        assert len(A[i]) == 59 and not A[i][i]
        for j in range(i):
            assert A[i][j] == A[j][i]
    for i, j, k in combinations(range(59), 3):
        value = {}
        for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
            addto(value, bracket0(A, A[a][b], {c: 1}))
        assert not value, (i, j, k)
    # P = span(e_1,...,e_58). Test the recursion using the matrix of
    # x -> ([x,e_j] mod U)_{j>=1} with domain U, in graded coordinates.
    cuts = [59 - n for n in DIMS]
    for a, b in zip(cuts[1:], cuts[2:]):
        cols = [{(j, r): c for j in range(1, 59) for r, c in A[i][j].items() if r < a}
                for i in range(a, 59)]
        assert not any(cols[b - a:])
        assert rank(cols) == b - a
    for i, j, r, expected in TESTS:
        rows = Rows()
        for x in range(cuts[i], 59):
            for y in range(cuts[j], 59):
                assert all(t >= cuts[r] for t in A[x][y])
                rows.insert({t: c for t, c in A[x][y].items() if t < cuts[r + 1]})
        assert len(rows) == expected
    print("G: 32509 Jacobi triples, recursive dimensions and five filtered ranks agree")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check_action()
    check_filtered()
    check_graded()
