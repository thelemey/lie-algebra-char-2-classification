#!/usr/bin/env python3
"""Note 37. Explicit Grishkov--Guerreiro table at n=1 and linear uniqueness of [W,W]."""
from itertools import combinations
import numpy as np
if not __debug__:
    raise RuntimeError("Run without -O")


def cross(i, j):
    # Mask representing the covector det(i,j,-) over F_2.
    a,b,c = (i >> k & 1 for k in range(3))
    x,y,z = (j >> k & 1 for k in range(3))
    return (b*z ^ c*y) | ((a*z ^ c*x) << 1) | ((a*y ^ b*x) << 2)


def dot(i, j):
    return (i & j).bit_count() & 1


def table():
    # Coordinates consist of a mask for the covector and a two-bit vector.
    basis = {}
    coords = {}
    for i in range(1,8):
        if i < 4:
            B = [(cross(i,4),0), (0,1), (0,2), (4,0)]
        else:
            B = [(1 ^ (dot(i,1)<<2),0), (0,1), (0,2), (2 ^ (dot(i,2)<<2),0)]
        basis[i] = B
        for mask in range(16):
            p, q = 0, 0
            values = [(mask >> j) & 1 for j in range(4)]
            for (x,u), bit in zip(B,values):
                if bit:
                    p ^= x
                    q ^= u
            assert dot(p,i) == 0 and (i,p,q) not in coords
            coords[i,p,q] = values
    out = np.zeros((28,28,28), dtype=np.int64)
    for i in basis:
        for j in basis:
            if i==j:
                continue
            for r,(x,u) in enumerate(basis[i]):
                for s,(y,v) in enumerate(basis[j]):
                    alt = ((u & 1)*(v >> 1)) ^ ((u >> 1)*(v & 1))
                    p = (dot(x,j)*y) ^ (dot(y,i)*x) ^ (alt*cross(i,j))
                    q = (dot(x,j)*v) ^ (dot(y,i)*u)
                    k = 4*((i^j)-1)
                    out[4*(i-1)+r,4*(j-1)+s,k:k+4] = coords[i^j,p,q]
    return out


def verify(T):
    assert np.array_equal(T,T.transpose(1,0,2))
    torus = set()
    for i in range(28):
        assert not T[i,i].any()
        power = (T[i] @ T[i]) % 2
        v = sum(int(power[4*(k-1),4*(k-1)])*k for k in (1,2,4))
        assert np.array_equal(power, np.diag([dot(v,k//4+1) for k in range(28)]))
        torus.add(v)
    assert {1,2,4} <= torus
    for i,j,k in combinations(range(28),3):
        triple = (T[i,j] @ T[k] + T[j,k] @ T[i] + T[k,i] @ T[j]) % 2
        assert not triple.any(), (i,j,k)

    # Compare every action with note 37. Matrices there act on columns.
    I = np.eye(4,dtype=np.int64)
    X,Y = np.zeros_like(I),np.zeros_like(I)
    X[1,0]=X[3,2]=Y[2,0]=Y[3,1]=1
    E = [None, X, Y.T, X ^ Y.T]
    F = [None, Y, X.T, Y ^ X.T]
    standard = np.zeros_like(T[:12])
    for i in (1,2,3):
        for j in (1,2,3):
            if i==j:
                continue
            for u in range(4):
                for v in range(4):
                    if not u & v:
                        standard[4*i-4+u,4*j-4+v,4*(i^j)-4+(u|v)] = 1
        for p in range(4):
            A = (E[i] @ F[i]) % 2
            if p not in (0,i):
                A ^= I
            for u,op in enumerate([A,E[i],F[i],I]):
                start,end = 12+4*p,12+4*(p^i)
                standard[4*i-4+u,start:start+4,end:end+4] = op.T
    assert np.array_equal(standard,T[:12])
    assert T[12:,12:,:12].any()
    print("28: 3276 Jacobi triples, toral squares, M and its action on W OK")


def second_table():
    # Coordinates on M_i use 1,t,t^2,t^3, on W_p use 1,x,y,xy.
    I = np.eye(4,dtype=np.int64)
    X,Y = np.zeros_like(I),np.zeros_like(I)
    X[1,0]=X[3,2]=Y[2,0]=Y[3,1]=1
    D = [None,Y.T^(X@Y),X.T^(X@Y),X.T^Y.T^(X@Y)]
    Z = [None,X,Y,X^Y]
    T = np.zeros((28,28,28),dtype=np.int64)
    for i in (1,2,3):
        for j in (1,2,3):
            if i==j:
                continue
            for u in range(4):
                for v in range(4-u):
                    T[4*i-4+u,4*j-4+v,4*(i^j)-4+u+v] = 1
        for p in range(4):
            A = (D[i] @ Z[i]) % 2
            if p not in (0,i):
                A ^= I
            for u,op in enumerate([A,D[i],Z[i],I]):
                start,end = 12+4*p,12+4*(p^i)
                idx = 4*i-4+u
                T[idx,start:start+4,end:end+4] = op.T
                T[start:start+4,idx,end:end+4] = op.T
                # Recover W-W via the anti-diagonal pairing in each block.
                T[start:start+4,end:end+4,idx^3] = op.T[:,::-1]
    return T


def rank(rows):
    pivots = {}
    for array in rows:
        row = int.from_bytes(np.packbits(array.ravel()).tobytes(),'little')
        while row:
            top = row.bit_length()-1
            if top not in pivots:
                pivots[top] = row
                break
            row ^= pivots[top]
    return len(pivots)


def verify_second(T):
    assert np.array_equal(T,T.transpose(1,0,2))
    paired = T[:,:,np.arange(28)^3]
    assert np.array_equal(paired,paired.transpose(1,2,0))
    assert not any(T[i,i].any() for i in range(28))
    for i,j,k in combinations(range(28),3):
        triple = (T[i,j] @ T[k] + T[j,k] @ T[i] + T[k,i] @ T[j]) % 2
        assert not triple.any(), (i,j,k)
    squares = [(t@t)%2 for t in T]
    torus = [np.diag([(j//4+1)>>k&1 for j in range(28)]) for k in range(3)]
    nil = [u for u in squares if not np.diag(u).any()]
    assert rank(squares)==rank(torus+nil)==rank(squares+torus)==6
    for i in range(12,28,4):
        for j, values in ((1,(0,1)),(2,(1,0))):
            assert all(np.array_equal(squares[i+j][4*k:4*k+4,4*k:4*k+4],bit*np.eye(4,dtype=np.int64))
                       for k,bit in enumerate(values))
    assert rank(nil)==3 and rank(squares+list(T))==34
    assert all(not ((D@D)%2).any() for D in nil)
    assert all(not ((D@H + H@D)%2).any() for D in squares for H in squares+torus)
    assert rank(T[12:,12:,:12].reshape(-1,12))==12
    print("28, second model: 3276 Jacobi triples, invariant form, envelope dimension 34")


def uniqueness(T):
    # One unknown per allowed output coefficient, unordered distinct inputs.
    W = range(12,28)
    def wt(i):
        return 1+i//4
    ids = {(i,j,k):n for n,(i,j,k) in enumerate(
        (i,j,k) for i,j in combinations(W,2) for k in range(12)
        if wt(i)^wt(j)==wt(k))}
    def var(i,j,k):
        index = ids.get((min(i,j),max(i,j),k))
        return 0 if index is None else 1 << index
    # In this part only M-W and M-M entries of T may be used.
    T = T.copy()
    T[12:,12:] = 0
    pivots = {}
    def add(row):
        while row:
            top = row.bit_length()-1
            if top not in pivots:
                pivots[top] = row
                return
            row ^= pivots[top]
    for a in range(12):
        for i,j in combinations(W,2):
            for k in range(12):
                row = 0
                for t in np.flatnonzero(T[a,:12,k]):
                    row ^= var(i,j,t)
                for t in np.flatnonzero(T[a,i]):
                    row ^= var(t,j,k)
                for t in np.flatnonzero(T[a,j]):
                    row ^= var(t,i,k)
                add(row)
    rank1 = len(pivots)
    for i,j,h in combinations(W,3):
        for k in W:
            row = 0
            for x,y,z in [(i,j,h),(j,h,i),(h,i,j)]:
                for t in np.flatnonzero(T[:12,z,k]):
                    row ^= var(x,y,t)
            add(row)
    assert (len(ids),rank1,len(pivots)) == (384,380,383)
    print("28: [W,W] has 384 variables, equation ranks 380 and 383, final nullity 1")


if __name__=="__main__":
    T = table()
    verify(T)
    uniqueness(T)
    U = second_table()
    verify_second(U)
    uniqueness(U)
    import json
    from pathlib import Path
    saved = json.loads(Path(__file__).with_name('tables28.json').read_text())
    for key, original in [('envelope31',T),('envelope34',U)]:
        restored = np.zeros_like(original)
        for i,j,indices in saved[key]:
            assert 0 <= i < j < 28 and not restored[i,j].any()
            restored[i,j,indices] = restored[j,i,indices] = 1
        assert np.array_equal(restored,original)
    print("28: both tables in tables28.json verified")
