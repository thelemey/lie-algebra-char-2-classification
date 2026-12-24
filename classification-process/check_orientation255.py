"""A pair with identical tensors of note 126 but opposite graph components."""
from itertools import combinations
from global_four import Data, Lift, dot, T
from check_global_growth import basis8, invariant8
from check_global_switch import check_cubics, square
from check_global_four import check


def oriented(n=6):
    w = [tuple(1 << j for j in range(n))]
    for _ in range(7):
        w.append(square(w[-1]))
    a, b, z = w[0], w[3], w[6]
    assert len(basis8([a, b, z, square(a), square(b), square(z)])) == 6
    D = Data(a, b, z, z)
    zero = [0]*D.size
    second = [z[i] if i == j else 0 for i, j in D.pairs]
    second.extend(T[z[i]][dot(z, D.K[j-2])] for i, j in D.Midx)
    check_cubics(D, zero)
    check_cubics(D, second)
    return D, zero, second


if __name__ == "__main__":
    D, zero, second = oriented()
    for i, j, k in combinations(D.V, 3):
        if i ^ j != k:
            assert dot(D.forms[2], D.d(i, j, k))
    prev = None
    for bit, data in enumerate((zero, second)):
        L = Lift(D, data)
        prof = invariant8(L)
        assert prev is None or prev == prof
        prev = prof
        rows = check(L)
        print("orientation", bit, "profile", prof, "Jacobi triples", rows, flush=True)
