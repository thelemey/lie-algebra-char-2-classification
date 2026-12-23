#!/usr/bin/env python3
"""Check the matrix criterion and the constructive lift in 02, over F4."""
from functools import reduce
from operator import xor
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O")

def add(seq):
    return reduce(xor, seq, 0)

def mul(x, y):  # omega^2 = omega + 1
    r = (x if y & 1 else 0) ^ (x << 1 if y & 2 else 0)
    return r ^ (7 if r & 4 else 0)

def sq(x):
    return mul(x, x)

def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]

def plus(A, B):
    return [[x ^ y for x, y in zip(a, b)] for a, b in zip(A, B)]

def tr(A):
    return list(map(list, zip(*A)))

def mat(A, B):
    return [[add(mul(x,y) for x,y in zip(row,col)) for col in tr(B)] for row in A]

def solve(A, b):  # free variables set to zero
    n = len(A[0])
    rows = [r[:] + [x] for r,x in zip(A,b)]
    piv = []
    for j in range(n):
        pos = len(piv)
        h = next((h for h in range(pos,len(rows)) if rows[h][j]),None)
        if h is None:
            continue
        rows[pos],rows[h] = rows[h],rows[pos]
        x = sq(rows[pos][j])
        rows[pos] = [mul(x,y) for y in rows[pos]]
        for k,r in enumerate(rows):
            if k != pos and r[j]:
                rows[k] = [a ^ mul(r[j],u) for a,u in zip(r,rows[pos])]
        piv.append(j)
    assert all(not any(r) for r in rows[len(piv):])
    x = [0]*n
    for j,r in zip(piv,rows):
        x[j] = r[-1]
    return x

def inv(A):
    M = tr([solve(A,e) for e in eye(len(A))])
    assert mat(A,M) == eye(len(A))
    return M

def flat(A):
    return sum(A, [])

def initial(B,S):
    n = len(B)
    # BK = S + I, K + K^t S = 0 are linear equations for K.
    def system(v):
        K = [v[i*n:i*n+n] for i in range(n)]
        return flat(mat(B,K)) + flat(plus(K,mat(tr(K),S)))
    x = solve(tr([system(e) for e in eye(n*n)]), flat(plus(S,eye(n)))+[0]*(n*n))
    K = [x[i*n:i*n+n] for i in range(n)]
    assert plus(eye(n),mat(B,K)) == S
    assert plus(K,tr(K)) == mat(mat(tr(K),B),K)
    return K

def lift(B, M, c):
    n = len(B)
    N = [[sq(x) for x in row] for row in M]
    def image(P):
        return [[mul(z,sq(c)) for z in row] for row in mat(mat(P,B),tr(P))]
    Bt = image(M)
    assert Bt == image(N)
    S = mat(inv(N), M)
    K = initial(B,S)
    l = 1 << n
    inds = range(n)
    bits = range(l)
    def zero():
        return [0]*l
    def unit(h):
        r = zero()
        r[h] = 1
        return r
    def lin(*pairs):
        return [add(mul(a,f[t]) for a,f in pairs if a) for t in bits]
    def prod(f,g):
        ans = zero()
        for i,x in enumerate(f):
            if x:
                for j,y in enumerate(g):
                    if y and not i & j:
                        ans[i^j] ^= mul(x,y)
        return ans
    def deriv(f,i):
        b = 1<<i
        return [0 if t&b else f[t|b] for t in bits]
    gs = [lin((1,unit(0)), (1,unit(1<<i))) for i in inds]
    def logder(f,i):
        return prod(gs[i],deriv(f,i))
    f = [lin(*[(row[j],unit(1<<j)) for j in inds]) for row in K]
    def primitive():
        h = [prod(f[i],gs[i]) for i in inds]
        for j in inds:
            for a in range(j):
                if B[a][j]:
                    for i in inds:
                        h[i] = lin((1,h[i]),(B[a][j],prod(f[a],deriv(f[j],i))))
        return h
    def check(h,r):
        for i in inds:
            for j in range(i):
                w = lin((1,deriv(h[i],j)),(1,deriv(h[j],i)))
                assert not any(w[t] for t in bits if t.bit_count() < r)
    depth = 1
    for r in range(1,n):
        h = primitive()
        check(h,r)
        for t in bits:
            if t.bit_count() == r+1:
                v = solve(tr(S),[a[t] for a in h])
                if any(v):
                    depth = r+1
                for i in inds:
                    f[i][t] ^= v[i]
    check(primitive(), n+1)
    # Change between the z-monomials and the group basis. The transform is involutive.
    def change(q):
        return [add(q[a] for a in bits if a & t == t) for t in bits]
    F = [lin(*[(u,f[i]) for i,u in enumerate(row)]) for row in mat(N,B)]
    vs = []
    for a in inds:
        alpha = [lin((N[a][j],unit(0)),(1,logder(F[a],j))) for j in inds]
        assert [x[0] for x in alpha] == M[a]
        assert [change(x)[0] for x in alpha] == N[a]
        # Kernel of D_j + alpha_j with augmentation 1
        def system(v):
            return flat([lin((1,logder(v,j)),(1,prod(alpha[j],v))) for j in inds])+[v[0]]
        v = solve(tr([system(unit(i)) for i in bits]),[0]*(n*l)+[1])
        vs.append(v)
    images = [unit(0)]
    for v in vs:
        images += [prod(p,v) for p in images]
    Y = [change(h) for h in images]
    assert all(not y[0] for y in Y[1:])
    inv(Y)
    def table(A):
        return [[add(A[i][j] for i in inds for j in inds if a>>i&1 and d>>j&1)
                 for d in bits] for a in bits]
    t, tt = table(B),table(Bt)
    assert all(any(row) for row in t[1:])
    for a in bits:
        for d in bits:
            p = zero()
            for i,x in enumerate(Y[a]):
                if x:
                    for j,y in enumerate(Y[d]):
                        p[i^j] ^= mul(t[i][j],mul(x,y))
            assert p == [mul(mul(c,tt[a][d]),v) for v in Y[a^d]]
    return depth

def trials():
    rng = Random(20261224)
    for n in (2,3,4,5,6):
        B = [[0]*n for _ in range(n)]
        for i in range(0,n-1,2):
            B[i][i+1] = B[i+1][i] = 1
        if n%2:
            B[0][-1] = B[-1][0] = 2
        depths = []
        for j in range(4 if n<6 else 2):
            M = eye(n)
            for _ in range(6):
                a = [[rng.randrange(4)] for _ in range(n)]
                if n%2:
                    a[0][0] = a[1][0] = a[-1][0] = 0
                    if n == 3:
                        a[1][0] = rng.randrange(4)
                U = plus(eye(n),mat(mat(B,a),tr(a)))
                M = mat(U,M)
            # Also change the binary coordinates in the target.
            M[0] = [x^y for x,y in zip(M[0],M[-1])]
            depths.append(lift(B,M,1+j%3))
        print("n =", n, "rank =", n-n%2, "highest correction degrees", depths)

if __name__ == "__main__":
    trials()
