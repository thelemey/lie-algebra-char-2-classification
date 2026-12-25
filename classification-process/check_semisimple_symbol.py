"""Note 153. Exact certificate for the symbol of the mixed Jacobi identity.
Requires SymPy. All tests are in a polynomial ring over F2.
"""
import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O")


def d(t):
    return t*(t+1)


def check():
    variables = sp.symbols("a b c x y z p q r U V W")
    a, b, c, x, y, z, p, q, r, U, V, W = variables
    diff = 0
    for _ in range(3):
        t = 1+a+b
        # The coefficient of p forces R_{a+b,c} to equal 'ext'.
        ext = (d(c)*U+t*((a+1)*V+(b+1)*W))/((a+1)*(b+1))
        first = d(b)*x+d(a)*y+(1+a)*(1+b)*p+U
        second = d(c)*(x+y+p)+d(a+b)*z+t*(1+c)*(q+r)+ext
        diff += first*second/t
        # Only squares survive; use the cyclic grouping of Note 153.
        diff -= (d(c)/t)*((1+a)*(1+b)*p**2 + d(b)*x**2 +
                          d(a)*y**2 + U**2/((1+a)*(1+b)))
        a, b, c, x, y, z, p, q, r, U, V, W = b, c, a, y, z, x, q, r, p, V, W, U
    numerator = sp.together(diff).as_numer_denom()[0]
    assert sp.Poly(numerator, *variables, modulus=2).is_zero
    print("Jacobi symbol: identity in 12 independent variables over F2 verified.")


if __name__ == "__main__":
    check()
