#!/usr/bin/env python3
"""Note 95. Equivariance and the first mixed Jacobi condition for two simple factors."""
from itertools import product
from check_psl4_modules import bits, add, insert, br, candidate

def check():
    m=candidate(1,z=1)
    n=len(m[0])
    d=len(m)
    assert (n,d)==(8,15)
    p={}

    def var(i,j,t):
        return 1 << (i*n*d+j*d+t)

    for i,j in product(range(n),repeat=2):
        for a,b in product(range(d),repeat=2):
            insert(p,add(var(u,j,b) for u in bits(m[a][i]))
                     ^ add(var(i,u,b) for u in bits(m[a][j]))
                     ^ add(var(i,j,t) for t in range(d) if br[a][t]>>b&1))
    first=len(p)
    for i,j,k,t in product(range(n),repeat=4):
        insert(p,add(var(i,j,a) for a in range(d) if m[a][k]>>t&1)
                 ^ add(var(k,j,a) for a in range(d) if m[a][i]>>t&1))
    print("sl4 cross bracket: unknowns, equivariance rank, final rank",d*n*n,first,len(p))
    assert (first,len(p))==(959,960)

if __name__=='__main__':
    check()
