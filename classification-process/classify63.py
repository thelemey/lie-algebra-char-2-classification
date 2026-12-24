"""Class labels for GF(256) parameters of notes 108 and 125.

Comparison means k-isomorphism over the algebraic closure, not isomorphism
over the input finite field. The caller supplies Data and its 18 coefficients,
not an arbitrary 63-dimensional multiplication table.
"""
from itertools import combinations
from global_four import T, sq, inv, add, scale, dot, total, Data, evaluate


def _quad(D, data, u, v):
    p, p2, polar, polar2, polar_u2 = (0,)*5
    for (i, j), c in zip(D.pairs, data):
        b = T[u[i]][v[j]] ^ T[v[i]][u[j]]
        b2 = T[sq[u[i]]][v[j]] ^ T[v[i]][sq[u[j]]]
        p ^= T[c][T[u[i]][u[j]]]
        p2 ^= T[sq[c]][T[v[i]][v[j]]]
        polar ^= T[c][b]
        polar2 ^= T[sq[c]][b]
        polar_u2 ^= T[sq[c]][b2]
    return p, p2, polar, polar2, polar_u2


def _M(D, data, x, d):
    return total(T[c][T[x[i]][d[j]]] for (i, j), c in zip(D.Midx, data[10:], strict=True))


def _sq(x):
    return tuple(sq[a] for a in x)


def _dual(D, f):
    # Return x,y in K with f(x)=1, f(y)=0, y nonzero.
    x, y = D.K
    if not dot(f, x):
        x, y = y, x
    if not dot(f, x):
        raise ValueError("Functional vanishes on K")
    x = scale(x, inv(dot(f, x)))
    return x, add(y, x, dot(f, y))


def _validate(D, data):
    if not isinstance(D, Data) or D.n != 4 or len(data) != 18:
        raise ValueError("Expected Data of rank four and 18 coefficients")
    if any(not isinstance(a, int) or not 0 <= a < 256 for a in data):
        raise ValueError("Coefficients must be GF(256) byte codes")
    for i, j, l in combinations(D.V, 3):
        if i ^ j != l and not dot(D.forms[2], D.d(i, j, l)):
            raise ValueError("H does not have full rank on a binary triple")
    for row in D.equations():
        if total(evaluate(op, c) for op, c in zip(row, data, strict=True)):
            raise ValueError("Cubic identity of note 108 failed")


def classify(D, data):
    """Return one of eight exceptional labels or ('III', 'family', t)."""
    _validate(D, data)
    A, B, z, q = D.forms
    u, d = _dual(D, z)
    U = (any(dot(f, d) for f in (_sq(A), _sq(B), add(_sq(q), q))) or
         any(_M(D, data, tuple(int(i == j) for j in D.I), d) for i in D.I))
    if not dot(q, d) and not dot(q, u):
        if not U:
            return ("I", "special")
        _, p2, omega, omega2, _ = _quad(D, data, u, d)
        b = _M(D, data, u, d) ^ _M(D, data, d, u) ^ omega2
        sigma2 = sq[b] ^ _M(D, data, d, d) ^ p2
        return ("I", int(bool(omega)), int(bool(sigma2)))
    if not dot(q, d):
        if not U:
            raise ValueError("Type II cannot have U=0")
        y, x = _dual(D, q)
        p, _, omega, _, omega2 = _quad(D, data, x, y)
        t = _M(D, data, _sq(x), y) ^ omega2 ^ T[p][dot(z, y)] ^ sq[omega]
        return ("II", int(bool(t)))
    if not U:
        return ("III", "special")
    v = scale(d, inv(dot(q, d)))
    u = add(u, v, dot(q, u))
    _, _, omega, _, omega2 = _quad(D, data, u, v)
    t = _M(D, data, _sq(u), v) ^ omega2 ^ sq[omega]
    return ("III", "family", t)


def isomorphic(left, right):
    """Each input is a (Data, coefficients) pair."""
    return classify(*left) == classify(*right)


if __name__ == "__main__":
    from global_four import example
    D = example(4, 2)
    for t in (0, 1, 2, 22):
        params = [0]*10 + list(scale((66, 96, 118, 84, 175, 95, 0, 0), t))
        print(classify(D, params))
