"""Exact Jacobi certificate in GF(2)[r,x,y,z]. No external packages."""
from itertools import product
# Polynomial = set of exponent tuples. Multiplication adds exponent tuples.
zero = frozenset()
one = frozenset({(0,0,0,0)})
r,x,y,z = [frozenset({tuple(int(i==j) for j in range(4))}) for i in range(4)]

def mul(*args):
    v = one
    for p in args:
        out = set()
        for a in v:
            for b in p:
                out.symmetric_difference_update([tuple(i+j for i,j in zip(a,b))])
        v = frozenset(out)
    return v

def check(A,B,C,D,E,F,U,sa,sb,sc):
    # A,B,C,D,E,F,U at a,b,c,a+b,a+c,b+c,a+b+c.
    # Functional coordinates of the three arguments are (p,q),(v,t),(w,l).
    p,q = sa
    v,t = sb
    w,l = sc
    # Inner brackets on the remaining original index. Cleared by AB, AC, BC.
    Jab = mul(C,C^r,p,v)^mul(D,B,q,v)^mul(D,A,p,t)
    Jac = mul(B,B^r,q,w)^mul(E,C,p,w)^mul(E,A,q,l)
    Jbc = mul(A,A^r,t,l)^mul(F,C,v,l)^mul(F,B,t,w)
    # First coordinate of Jacobi, multiplied by ABCDE.
    n1 = mul(p^q,Jbc,A,D,E)
    n2 = (mul(A,A^r,v^t,Jac,D)^mul(U,v,Jac,D,E)
          ^mul(U,q,w,v^t,A,B,C,D))
    n3 = (mul(A,A^r,w^l,Jab,E)^mul(U,w,Jab,D,E)
          ^mul(U,p,v,w^l,A,B,C,E))
    assert not (n1^n2^n3)

def main():
    A,B,C,D,E,F,U = (r^x,r^y,r^z,r^x^y,r^x^z,r^y^z,r^x^y^z)
    pairs = [(one,zero),(zero,one)]
    for args in product(pairs,repeat=3):
        check(A,B,C,D,E,F,U,*args)
    print("All 8 trilinear coefficients vanish in GF(2)[r,x,y,z].")
    print("The other coordinates follow by cyclic permutation.")

if __name__ == "__main__":
    main()
