"""Exact symbolic checks for the revised Note 207. Standard Python 3.

No Lie table and no randomly chosen field elements. Scalars are Laurent
polynomials over F_2. The operator letters T,U,D do not commute.
The only reductions of operator words are DD=0, DT=TD+1, DU=UD+1.
"""
from functools import lru_cache
from itertools import product


@lru_cache(None)
def reduce_word(word):
    """XOR of words. Each step removes D's or moves one to the right."""
    for r in range(len(word) - 1):
        if word[r] != "D":
            continue
        if word[r+1] == "D":
            return frozenset()
        left, right = word[:r], word[r+2:]
        return (reduce_word(left + word[r+1] + "D" + right)
                ^ reduce_word(left + right))
    return frozenset([word])


class Poly(frozenset):
    """A monomial consists of a sorted scalar word and an operator word.

    The capital letters H,J in the scalar word stand for h^(-1),j^(-1).
    In the proof h=alpha, j=eta. Greek mu is denoted by m here.
    """
    def __add__(self, other):
        return Poly(self ^ other)

    def __mul__(self, other):
        out = set()
        for (r, x), (s, y) in product(self, other):
            t = r+s
            for z in "hj":
                n = min(t.count(z), t.count(z.upper()))
                t = t.replace(z, "", n).replace(z.upper(), "", n)
            scalar = "".join(sorted(t))
            for w in reduce_word(x+y):
                out.symmetric_difference_update([(scalar, w)])
        return Poly(out)

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        result = one
        for _ in range(n):
            result = result*self
        return result


def scalar(word):
    return Poly([("".join(sorted(word)), "")])


def op(x):
    return Poly([("", x)])


zero, one = Poly(), scalar("")
T, U, D = map(op, "TUD")


def paths():
    A, B, C = map(scalar, "ABC")
    # Common denominators for the two sums in (3).
    def numerator(x, y, z):
        return (y+z) + (x+y) + x
    assert numerator(A, B, C) == numerator(B, A, C) == C
    # r(A,B,C) = alpha/eta
    def r(a, b, c):
        return b*(a+c), a*(b+c)
    n, d = r(A, B, C)
    m, e = r(A, B+C, C)
    assert n*m*A**2 == d*e*(A+C)**2 != zero
    # The coefficient of I after multiplication by A in the quotient.
    assert A*(A+C)+(A+C)**2 == C*(A+C) != zero
    # The old scalar contradiction really has disappeared.
    assert (A+C)**2 + C**2 == A**2
    print("path sums, comparison and rank-two polarization: OK")


def elimination():
    h, hi, j, ji, a, b, c, e = map(scalar, "hHjJabce")
    H, J = h + h**2*D, j + j**2*D
    P, Q = hi+D, ji+D  # normalized Z'Y', Y'Z'
    assert P*H == H*P == Q*J == J*Q == one
    assert D*T+T*D == D*U+U*D == one
    assert P*T*H == T+H and Q*U*J == U+J

    # The four evaluations (8). Divide on the LEFT by the common W.
    # X is W^(-1) ZY', L is W^(-1) YZ'. No T,U commutation used.
    X = (Q*U*J+c*Q+b*P)*P
    L = (P*T*H+a*P+e*Q)*Q
    assert X*H+b*P == Q*U*J+c*Q
    assert L*J+e*Q == P*T*H+a*P
    residual = X*T*H + a*X + b*P*T + L*U*J + c*L + e*Q*U
    constant = h**2 + j**2 + a+b+c+e + a*b*hi**2 + c*e*ji**2
    assert residual == T*U + U*T + constant
    print("four evaluations: residual = TU+UT + scalar: OK")

    # Adjoint for omega^P: T*=T, D*=D, U*=(1+mD) U (1+mD).
    m = scalar("m")
    G = one+m*D
    starU = G*U*G
    assert G**2 == one
    assert starU == U+m+m**2*D
    adjoint_residual = starU*T + T*starU + constant
    assert residual + adjoint_residual == m**2 != zero
    print("residual + adjoint residual = mu^2 I: OK")


def cubic():
    # Write the two paths formally in the basis ZY, ZY', Z'Y
    # and keep D on the right, using ZDY=ZYD+ZY' and
    # DZY=ZYD+ZY'+Z'Y. Coefficients p,v,w are independent.
    p, v, w = map(scalar, "pvw")
    alpha = p+v+w
    raw = (alpha + p**2*D + v**2*D + w**2*D, v**2+w**2, w**2)
    assert raw == (alpha+alpha**2*D, (v+w)**2, w**2)
    print("cubic terms on either path: OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    paths()
    cubic()
    elimination()
