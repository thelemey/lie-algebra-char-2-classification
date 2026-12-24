#!/usr/bin/env python3
"""Note 47. Weight-preserving filtered brackets of the exterior model.
Exact binary row reduction. No saved certificate or third-party package needed.
"""
from itertools import combinations
from check_exterior import basis, bits, bracket, contract, mul, rank, table, xor

if not __debug__:
    raise RuntimeError("Run without -O")

T, PAIRS, POS = table(4, basis)
N = len(T)
R = range(N)
WT = [a for a, _ in PAIRS]
DEG = [(i % 8).bit_count()-1 for i in R]
BLOCKS = {(a,d): tuple(i for i in R if WT[i] == a and DEG[i] == d)
          for a in range(1,16) for d in range(-1,3)}
TRIPLES = list(combinations(R,3))
SUPPORT = [[tuple(bits(v)) for v in row] for row in T]


def space(h):
    one = [(i,j) for i in R for j in BLOCKS.get((WT[i],DEG[i]+h),())]
    slots = [[BLOCKS.get((WT[i]^WT[j],DEG[i]+DEG[j]+h),()) for j in R] for i in R]
    two = [(i,j,k) for i,j in combinations(R,2) for k in slots[i][j]]
    index = {t:v for v,t in enumerate(two)}
    index.update({(j,i,k):v for (i,j,k),v in list(index.items())})
    # d of each elementary one-cochain i -> p
    boundaries = []
    for i,p in one:
        u = 0
        for j in R:
            if j != i:
                for k in SUPPORT[p][j]:
                    u ^= 1 << index[i,j,k]
        for j,k in combinations(R,2):
            if T[j][k] >> i & 1:
                u ^= 1 << index[j,k,p]
        boundaries.append(u)
    return two, index, slots, boundaries


def rows_for(h, index, slots, lower):
    # Right-hand side is bit 0. Unknown v has bit 1+v.
    # lower consists of the already chosen coefficients of degrees 1 through h-1.
    for i,j,l in TRIPLES:
        target = BLOCKS.get((WT[i]^WT[j]^WT[l], DEG[i]+DEG[j]+DEG[l]+h))
        if not target:
            continue
        rows = dict.fromkeys(target,0)
        for a,b,c in ((i,j,l),(j,l,i),(l,i,j)):
            for p in slots[a][b]:
                e = 2 << index[a,b,p]
                for k in SUPPORT[p][c]:
                    rows[k] ^= e
            for p in SUPPORT[a][b]:
                for k in target:
                    rows[k] ^= 2 << index[p,c,k]
            for L,M in zip(lower,reversed(lower)):
                for p in bits(L[a][b]):
                    for k in bits(M[p][c]):
                        rows[k] ^= 1
        yield from rows.values()


def eliminate(rows):
    pivots = {}
    count = 0
    for v in rows:
        count += 1
        while v:
            assert v != 1, "Inconsistent lifting equations"
            p = v.bit_length()-1
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return pivots, count


def solve(pivots, x):
    # Free bits in x have been fixed. Back substitution in increasing order.
    for i,r in sorted(pivots.items()):
        assert not (x >> i & 1)
        if (x & r).bit_count() & 1:
            x |= 1 << i
    assert all(not ((x & r).bit_count() & 1) for r in pivots.values())
    return x >> 1


def expand(two, x):
    B = [[0]*N for _ in R]
    for p in bits(x):
        i,j,k = two[p]
        B[i][j] ^= 1 << k
        B[j][i] ^= 1 << k
    return B


def twist(index, z):
    # z is a monomial mask. Its polynomial code is 1 << z.
    v = 0
    for i,j in combinations(R,2):
        a,p = PAIRS[i]
        b,q = PAIRS[j]
        if a == b:
            continue
        value = contract(a^b, mul(mul(p,q),1 << z))
        for k in bits(POS[a^b,value]):
            v ^= 1 << index[i,j,k]
    return v


def changes(index, z, C, quadratic):
    # D is multiplication by contraction of z with the weight.
    D = [POS[a,mul(contract(a,1 << z),p)] for a,p in PAIRS]
    v = w = 0
    for i,j in combinations(R,2):
        assert xor(D[r] for r in SUPPORT[i][j]) == (
            xor(T[r][j] for r in bits(D[i])) ^ xor(T[i][r] for r in bits(D[j])))
        value = (xor(D[r] for r in bits(C[i][j]))
                 ^ xor(C[r][j] for r in bits(D[i]))
                 ^ xor(C[i][r] for r in bits(D[j])))
        for k in bits(value):
            v ^= 1 << index[i,j,k]
        if quadratic:
            for k in bits(bracket(T,D[i],D[j])):
                w ^= 1 << index[i,j,k]
    return v,w


def verify_exceptional(lower):
    M = [[T[i][j] ^ xor(t[i][j] for t in lower) for j in R] for i in R]
    assert all(M[i][i] == 0 and M[i] == [row[i] for row in M] for i in R)
    for i,j,k in TRIPLES:
        assert not xor(M[p][c] for a,b,c in ((i,j,k),(j,k,i),(k,i,j))
                       for p in bits(M[a][b]))
    Z = M[0]
    for _ in range(4):
        Z = [xor(Z[k] for k in bits(x)) for x in Z]
    out = [x >> 8 for x in Z[8:16]]
    assert Z[8:16] == [x << 8 for x in (0,3,0,12,0,48,0,192)]
    print("Exceptional bracket: all Jacobi triples OK, ad(v0)^16 on weight 2:", out)


def main():
    expected = [(225,8820,254070,8600,219,1),
                (90,3780,111795,3688,86,6),
                (15,945,32805,927,14,4),
                (0,105,5670,104,0,1)]
    lower = []
    for h in range(1,5):
        two, index, slots, bd = space(h)
        piv, count = eliminate(rows_for(h,index,slots,lower))
        b = rank(bd)
        data = (len(bd),len(two),count,len(piv),b,len(two)-len(piv)-b)
        print(f"h={h}: C1 C2 C3 rank(d2) rank(d1) H2 =", *data, flush=True)
        assert data == expected[h-1]
        # All rows have the same linear part as in the homogeneous problem.
        def cocycle(u):
            return all(not ((r & (u << 1)).bit_count() & 1) for r in piv.values())
        assert all(cocycle(u) for u in bd)
        if h == 1:
            assert 2 not in piv
            x = solve(piv, 1 << 2)
            assert rank(bd+[x]) == b+1
        else:
            monomials = [z for z in range(16) if z.bit_count() == h]
            twists = [twist(index,z) for z in monomials]
            assert all(cocycle(u) for u in twists)
            assert rank(bd+twists) == b+len(twists) == len(two)-len(piv)
            for z,t in zip(monomials,twists):
                v,w = changes(index,z,lower[0],h==2)
                assert rank(bd+[t^v]) == b
                if h == 2:
                    assert rank(bd+[t^w]) == b
            x = solve(piv, 1)
        print(f"h={h}: representative entries {x.bit_count()}", flush=True)
        lower.append(expand(two,x))
    verify_exceptional(lower)


if __name__ == "__main__":
    main()
