"""Nilpotent characters in a Lagrangian three-space, canonical F2 frames."""
from itertools import combinations, product
from functools import lru_cache, reduce
from operator import xor
from check_semisimple126 import basis, labels, module, tensor, br

if not __debug__:
    raise RuntimeError("Run without -O")

U = range(1,8)
W = range(16)
S = range(14)


def bits(x):
    while x:
        b = x & -x
        x ^= b
        yield b.bit_length()-1


def total(it):
    return reduce(xor, it, 0)


def mv(A, v):
    return total(A[i] for i in bits(v))


def transpose(A):
    return [sum((1<<j) for j in range(len(A)) if (A[j]>>i)&1)
            for i in range(len(A))]


def rref(rows):
    pivots = {}
    for v in rows:
        for i in sorted(pivots):
            if (v>>i)&1:
                v ^= pivots[i]
        if v:
            i = (v&-v).bit_length()-1
            for j in pivots:
                if (pivots[j]>>i)&1:
                    pivots[j] ^= v
            pivots[i] = v
    return [pivots[i] for i in sorted(pivots)]


def dual(B):
    # dual frame for a basis of k^3 over F2
    return tuple(next(t for t in U if mv(transpose(B),t)==1<<i) for i in range(3))


@lru_cache(None)
def transported(B):
    # Images of the standard S basis in coordinates of the frame B.
    F = [sum(1<<(2*j+p) for j in bits(M[i]))
         for i in range(3) for p,M in enumerate((transpose(dual(B)),transpose(B)))]
    def transform(v):
        return total(1 << labels.index(tuple(sorted((s,t))))
                     for a,b in v for s in bits(F[a]) for t in bits(F[b])
                     if s != t and {s,t}!={0,1})
    return [transform(v) for v in basis]


def mod(w):
    return [[sum(1<<j for j in v if v[j]) for v in X] for X in module(0,w)]


def local(B, w):
    X = mod(w)
    return [[total(X[s][i] for s in bits(y)) for i in W] for y in transported(B)]


@lru_cache(None)
def canonical(a):
    x,y = [i for i in U if not (a&i).bit_count()%2][:2]
    z = next(i for i in U if (a&i).bit_count()%2)
    return local((x,y,z),(0,1,0,0))


def isometry(a,B,w):
    # Columns of the unique binary intertwiner from local to canonical.
    X = canonical(a)
    F = transpose(dual(B))
    Y = [[total(X[s][i] for s in bits(y)) for i in W] for y in transported(tuple(F))]
    rows = rref(v for A in Y[4:] for v in transpose(A))
    assert len(rows)==15
    p = [(v&-v).bit_length()-1 for v in rows]
    j, = set(W)-set(p)
    v = (1<<j) | sum(1<<i for i,r in zip(p,rows) if (r>>j)&1)
    T = [v]
    for m in range(1,16):
        q = m&-m
        T.append(mv(Y[q.bit_length()-1],T[m^q]))
    for i,j in product(W,repeat=2):
        assert total(int(T[j]>>(15-t)&1) for t in bits(T[i]))==int(i+j==15)
    for X1,Y1 in zip(local(B,w),X):
        assert all(mv(T,X1[i])==mv(Y1,T[i]) for i in W)
    return T


@lru_cache(None)
def mixed(a,b):
    # e is common, y and z satisfy D_a=e wedge y, D_b=e wedge z.
    def orth(a):
        return [v for v in U if not (a&v).bit_count()%2]
    e, = set(orth(a)) & set(orth(b))
    y = next(v for v in orth(a) if v!=e)
    z = next(v for v in orth(b) if v!=e)
    B = (e,y,z)
    u,v,w = (0,1,0,0),(0,0,0,1),(0,1,0,1)
    X,Y,Z = (isometry(i,B,t) for i,t in [(a,u),(b,v),(a^b,w)])
    def convert(T):
        out = set()
        for i,j,k in T:
            # use the inverse isometry on each argument
            for t in product(bits(X[15-i]),bits(Y[15-j]),bits(Z[15-k])):
                p = tuple(15-h for h in t)
                out.symmetric_difference_update([p])
        return out
    Q = {(15^(1<<i),15^(1<<(i^1))):1 for i in range(4)}
    return [convert(tensor(module(0,u),module(0,v),q)) for q in (Q,{(15,15):1})]


def matrix(a,b,c):
    out = {}
    d = a^b^c
    for o in range(3):
        for p,T in enumerate(mixed(a,b)):
            for q,R in enumerate(mixed(c,d)):
                mask = 1<<(4*o+2*p+q)
                for i,j,m in T:
                    for k,l,n in R:
                        if m+n==15:
                            u = i,j,k
                            h = u[3-o:]+u[:3-o]+(l,)
                            out[h] = out.get(h,0)^mask
        a,b,c = b,c,a
    return out


def verify_modules():
    for a in U:
        X = canonical(a)
        for i,j in product(S,repeat=2):
            for m in W:
                lhs = mv(X[i],X[j][m])^mv(X[j],X[i][m])
                assert lhs == total(X[k][m] for k in br[i][j])
        for i in S:
            x,y = labels[i]
            # H_{01},H_{23} are the only toroidal elements of this basis.
            toral = x == y^1
            value = (a >> (3-x//2-y//2)) & 1 if x%2 and y%2 else 0
            for m in W:
                assert mv(X[i],X[i][m]) == ((X[i][m] if toral else 0) ^
                                              ((1<<m) if value else 0))
    print("Seven representations with the prescribed characters verified.")


def constant_reduced(row):
    # Bits 0,4,8 are three copies of the same constant 1.
    return row ^ (row&0x110) ^ ((row>>4)&1) ^ ((row>>8)&1)


def certify():
    verify_modules()
    for a,b in combinations(U,2):
        for x,y,z in zip(mixed(a,b),mixed(b,a),mixed(b,a^b)):
            assert x == {(j,i,k) for i,j,k in y} == {(k,i,j) for i,j,k in z}
    mat = matrix(1,2,4)
    reduced = {mask:constant_reduced(v) for mask,v in mat.items()}
    for mask in product(W,repeat=4):
        assert not reduced.get(mask,0)&1
    test = {(0,0,14,11):(3,), (1,10,11,9):(1,2), (0,8,14,11):(1,5),
            (1,2,15,11):(1,6), (1,3,14,10):(1,9), (0,8,0,11):(1,10)}
    for mask,indices in test.items():
        assert reduced[mask] == sum(1<<i for i in indices)
    assert rref(reduced.values()) == [sum(1<<i for i in row) for row in
        [(1,10),(2,10),(3,),(5,10),(6,10),(7,),(9,10),(11,)]]
    print("Symmetry and all 65536 constant coefficients verified.")
    print("Six forcing rows verified. Rank in linear and product variables: 8.")


if __name__=="__main__":
    certify()
