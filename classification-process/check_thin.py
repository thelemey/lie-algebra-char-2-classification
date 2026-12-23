"""Reconstruct thin tables using the data of note 10. Standard Python 3."""
from itertools import combinations, permutations
from random import Random

# GF(65536), polynomial x^16+x^12+x^3+x+1. Check that x is primitive.
exp, log, u = [], {}, 1
for power in range(65535):
    assert u not in log and u
    log[u] = power
    exp.append(u)
    u <<= 1
    if u >> 16:
        u ^= 0x1100B
assert u == 1

def mul(*args):
    if 0 in args:
        return 0
    return exp[sum(log[u] for u in args) % 65535]

def inv(a):
    assert a
    return exp[-log[a] % 65535]

def bits(a):
    while a:
        i = a & -a
        yield i
        a ^= i

def dot(row, v):
    result = 0
    for i in bits(v):
        result ^= row[i]
    return result

def linear_kernel(lines):
    m = [r[:] for r in lines]
    pivots = []
    for i in range(len(m[0])):
        pos = len(pivots)
        v = next((h for h in range(pos,len(m)) if m[h][i]), None)
        if v is None:
            continue
        m[pos],m[v] = m[v],m[pos]
        d = inv(m[pos][i])
        m[pos] = [mul(x,d) for x in m[pos]]
        for j,r in enumerate(m):
            if j != pos and r[i]:
                m[j] = [x^mul(r[i],y) for x,y in zip(r,m[pos])]
        pivots.append(i)
    for i in range(len(m[0])):
        if i not in pivots:
            v = [0]*len(m[0])
            v[i] = 1
            for j,h in enumerate(pivots):
                v[h] = m[j][i]
            yield v

def reconstruct(n, single, data, choose):
    basis = list(bits((1 << n)-1))
    row = {i: single[i].copy() for i in basis}
    def p(a,b):
        return dot(row[a], b)
    for i, j in combinations(basis, 2):
        row[i^j] = {i: 1, j: 1}
    def C(a,b):
        return mul(p(a,b),p(b,a),inv(p(a^b,a)))
    def term(a,b,c):
        return mul(C(a,b),C(a^b,c))
    def ratio(a,b,c):
        return mul(term(b,c,a)^term(c,a,b),p(a^b^c,c),
                   inv(mul(p(a,b),p(b,a),p(c,a^b))))

    def three(S):
        i,j,k = S
        u = sum(S)
        X = {i:1, j:data[S]}
        X[k] = mul(C(j,k)^mul(C(i,k),X[j]),inv(C(i,j)))
        for i,j,k in permutations(S):
            # Jacobi on i,j,i+k then j,i+k,i+j
            Y = mul(p(i,u),p(i,u),inv(X[i]))
            W = mul(term(i^k,i,j)^mul(X[j],Y),inv(C(i,j)))
            Z = mul(term(j,i^j,i^k)^mul(W,C(j^k,j)),inv(X[j]))
            t = exp[log[mul(X[k],Z)]*32768 % 65535]
            if k in row[i^j]:
                assert row[i^j][k] == t
            row[i^j][k] = t
    for S in combinations(basis,3):
        three(S)

    def four(S):
        u = sum(S)
        parts = [S[0]^j for j in S[1:]]
        columns = parts + list(S)
        def col(a):
            return columns.index(a if a in columns else u^a)
        Z = []
        for i,j in combinations(S,2):
            b = u^i^j
            line = [0]*7
            line[col(b)],line[col(i)],line[col(j)] = C(i,j),C(j,b),C(i,b)
            Z.append(line)
        ker = list(linear_kernel(Z))
        assert 1 <= len(ker) <= 2
        if len(ker)==2:
            assert not list(linear_kernel([list(t) for t in zip(*[v[:3] for v in ker])]))
        # The test oracle selects the branch belonging to the input sample.
        # The real reconstruction takes the at most two points of the conic.
        v = choose(S,columns)
        assert v[0] == 1
        assert all(not xor(mul(a,b) for a,b in zip(v,r)) for r in Z)
        def X(a):return v[col(a)]
        w = [mul(p(a,u^a),p(u^a,a)) for a in parts]
        def conic(t):
            return xor(mul(w[i],t[(i+1)%3],t[(i+2)%3]) for i in range(3))
        assert not conic(v)
        if len(ker)==2:
            assert any(conic(t) for t in ker+[[x^y for x,y in zip(*ker)]])
        new = {}
        for j in S:
            i = next(i for i in S if i!=j)
            a,b = i^j,u^i^j
            ci = mul(p(i,u),p(i,u),inv(X(i)))
            # Jacobi on a,b,i and then on a,b,b+i
            V = mul(mul(X(a),ci)^term(i,a,b),inv(C(b,i)))
            W = mul(term(b,b^i,a)^mul(V,C(u^i,b)),inv(X(a)))
            new[j] = exp[(log[mul(W,p(j,u),p(j,u),inv(X(j)))] * 32768) % 65535]
            row[u^j][j] = W
        assert not xor(new.values())
        assert all(dot(new,a)==mul(w[h],inv(X(a))) for h,a in enumerate(parts))
        # W=C(u,u+j) and X(j)=C(j,u+j). Their product is the square of p_(u+j)(j).
        for j in S:
            row[u^j][j] = exp[(log[mul(row[u^j][j],X(j))] * 32768) % 65535]
        return new

    for size in range(3, n+1):
        for S in combinations(basis, size):
            u = sum(S)
            i = S[0]
            row[u] = {i: 1}
            for j in S[1:]:
                row[u][j] = ratio(u^i,i,j)
            assert p(u,u) == 0
            if size > 3:
                a = S[0]^S[1]
                for k in basis:
                    if not k & u:
                        row[u][k] = mul(p(u,a),ratio(a,u^a,S[0]^S[2]^k))
                        row[u][k] ^= p(u,S[0]^S[2])
        if size == 3:
            for S in combinations(basis, 4):
                four(S)
    return row

def xor(seq):
    t = 0
    for v in seq:t ^= v
    return t


def sample(n, rng):
    B = list(bits((1 << n)-1))
    V = list(range(1,1 << n))
    for _ in range(100):
        M = {i:rng.randrange(65536) for i in B}
        c = {(a,b):a^b^mul(a,dot(M,b))^mul(b,dot(M,a))
             for a in V for b in V}
        if any(not c[a,b] for a,b in combinations(V,2)):
            continue
        def product(i,j,k,l):
            return mul(c[i^j,k], c[i^k,l], c[i^l,j])
        if all(product(i,j,k,l)!=product(i,j,l,k)
               for i,j,k,l in combinations(B,4)):
            break
    else:
        raise AssertionError("no open sample")
    # Independent check of all basis triples not on a line.
    for a,b,d in combinations(V,3):
        if a^b^d:
            assert not (mul(c[a,b],c[a^b,d]) ^ mul(c[b,d],c[b^d,a])
                        ^ mul(c[d,a],c[d^a,b]))
    rows, scales = {}, {}
    for a in V:
        anchor = next(i for i in B if i!=a) if a in B else a & -a
        scale = inv(mul(c[a,anchor],c[a,a^anchor]))
        scales[a] = scale
        rows[a] = {i:mul(scale,c[a,i],c[a,a^i]) if i!=a else 0 for i in B}
    def lift(a,b):
        return mul(c[a,b],c[a,b],scales[a],scales[b])
    data = {(i,j,k):mul(lift(j,i^k),inv(lift(i,j^k))) for i,j,k in combinations(B,3)}
    def choose(S,columns):
        u = sum(S)
        v = [mul(c[a,u^a],c[a,u^a],scales[a],scales[u^a]) for a in columns]
        return [mul(y,inv(v[0])) for y in v]
    found = reconstruct(n, {i:rows[i] for i in B},data,choose)
    assert rows == found
    for a,b in combinations(V,2):
        p = lambda i,j:dot(found[i],j)
        assert mul(p(a,b),p(b,a),inv(p(a^b,a))) == mul(
            c[a,b],c[a,b],scales[a],scales[b],inv(scales[a^b]))
    return len(V)

if __name__ == "__main__":
    rng = Random(213)
    for n in range(3,8):
        for trial in range(3):
            count = sample(n,rng)
        print("rank", n, "weights", count, "3 reconstructions OK")
