#!/usr/bin/env python3
"""Exact checks for the ADE and cotriangular reductions in 03--05."""
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O")

def rank(rows):
    a = {}
    for x in rows:
        while x:
            j = x.bit_length()
            if j in a:
                x ^= a[j]
            else:
                a[j] = x
                break
    return len(a)

def check_E(n):
    # A chain on n-1 nodes with one leaf at the third vertex.
    adj = [set() for _ in range(n)]
    for i, j in [(i, i+1) for i in range(n-2)] + [(2,n-1)]:
        adj[i].add(j)
        adj[j].add(i)
    def pair(v,i):
        return 2*v[i]-sum(v[j] for j in adj[i])
    def form(v,w):
        return sum(x*pair(w,i) for i,x in enumerate(v))
    def row(v):
        return sum((pair(v,i) % 2) << i for i in range(n))
    roots = [tuple(int(i==j) for j in range(n)) for i in range(n)]
    seen = set(roots)
    for v in roots:
        for i in range(n):
            t = list(v)
            t[i] -= pair(v,i)
            w = tuple(t)
            if w not in seen:
                roots.append(w)
                seen.add(w)
    assert len(roots) == {6:72,7:126,8:240}[n]
    pos = [r for r in roots if min(r) >= 0]
    assert len(pos)*2 == len(roots)
    W = {row(r):r for r in pos}
    assert len(W) == len(pos) and 0 not in W
    assert rank(W) == {6:6,7:6,8:8}[n]
    for v,w in combinations(pos,2):
        p = form(v,w)
        assert abs(p) <= 1
        if n != 7:
            assert (row(v)^row(w) in W) == bool(p)
        if p:
            assert tuple(x-p*y for x,y in zip(v,w)) in seen
    # Jacobi on the root vectors with integral coefficients reduced mod 2.
    neg = lambda v:tuple(-i for i in v)
    total = {(v,w):tuple(i+j for i,j in zip(v,w)) for v in roots for w in roots}
    def active(v,w,z):
        if v == neg(w):
            return sum((a&1) * ((rowmap[v] >> i)&1) for i,a in enumerate(z))&1
        return int(total[v,w] in seen)
    rowmap = {v:row(v) for v in roots}
    for v,w,z in combinations(roots,3):
        t = tuple(i+j for i,j in zip(total[v,w],z))
        if not any(t):
            assert rowmap[v]^rowmap[w]^rowmap[z] == 0
        elif t in seen:
            assert not(active(v,w,z)^active(w,z,v)^active(z,v,w))
    print("E", n, "roots", len(roots), "pairs",len(pos), "toral rank", rank(W))

def orthogonal(n, sign):
    def beta(x,y):
        return sum(((x>>j & 1)*(y>>(j+1)&1) ^
                    (y>>j & 1)*(x>>(j+1)&1)) for j in range(0,n,2))&1
    def q(x):
        return (sum(((x>>j)&3)==3 for j in range(0,n,2))
                +sign*((x&1)^((x>>1)&1))) & 1
    delta = {x for x in range(1<<n) if q(x)}
    assert len(delta)==2**(n-1)-(-1)**sign*2**(n//2-1)
    assert rank(delta)==n
    a = min(delta)
    N = [v for v in delta if beta(a,v)]
    test = next(((v,w,z) for v,w,z in combinations(N,3)
                 if not(beta(v,w) or beta(w,z) or beta(z,v))), None)
    assert bool(test) == ((n,sign)!=(6,0))
    print("O",n,sign,"vertices",len(delta),"triple",test)

def triangle(m):
    allbits = (1<<m)-1
    def cl(v):
        return min(v,v^allbits) if not m%2 else v
    pts = {cl((1<<i)^(1<<j)) for i,j in combinations(range(m),2)}
    assert rank(pts)==m-1-(not m%2)
    for x,y in combinations(pts,2):
        assert (cl(x^y) in pts) == (m==6 or bool((x&y).bit_count()%2))

if __name__=="__main__":
    for n in (6,7,8):
        check_E(n)
    for n in (6,8,10):
        for sign in (0,1):
            orthogonal(n,sign)
    for m in range(5,25):
        triangle(m)
    print("Triangular checks, 5 through 24: passed")
