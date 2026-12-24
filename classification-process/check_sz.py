#!/usr/bin/env python3
"""Notes 38-40. Exact nontrivial changes of torus and radical dimensions over GF(2^16)."""
from itertools import combinations
from random import Random
from check_thin import mul, inv, linear_kernel, bits

if not __debug__:
    raise RuntimeError("Run without -O")


def add(x, y):
    return tuple(i ^ j for i, j in zip(x,y))


def scale(a, x):
    return tuple(mul(a,i) for i in x)


def val(x, a):
    r = 0
    for bit in bits(a):
        r ^= x[bit.bit_length()-1]
    return r


def rank(rows):
    if not rows:
        return 0
    return len(rows[0])-len(list(linear_kernel(rows)))


def weight(Z, a):
    i = next(i for i,x in enumerate(Z) if val(x,a))
    pivot = scale(inv(val(Z[i],a)), Z[i])
    return [add(x,scale(val(x,a),pivot)) for j,x in enumerate(Z) if j!=i]


def check(n, m):
    rng = Random(n*100 + m)
    V = range(1,1<<n)
    triples = [(a,b,c) for a,b,c in combinations(V,3) if a^b^c]
    def generic(rows):
        if rank(rows)!=m:
            return False
        evals = {a: [val(x,a) for x in rows] for a in V}
        return all(rank([evals[a],evals[b],evals[c]])==3 for a,b,c in triples)
    def randvec():
        return tuple(rng.randrange(65536) for _ in range(n))
    # The switch centre is the first binary basis vector.
    a = 1
    for _ in range(100):
        h = (0,)+randvec()[1:]
        t = tuple(mul(u,u) for u in h)
        x = add(t,h)
        Z = [x]+[randvec() for j in range(m-1)]
        def step(z, v):
            return add(z,scale(val(z,a),v))
        Z1 = [step(z,h) for z in Z]
        if generic(Z) and generic(Z1) and (n==m or rank(Z+Z1)>m):
            break
    else:
        raise RuntimeError("No suitable parameters")
    assert rank(Z1+[step(z,t) for z in Z])==m
    assert rank(Z+[step(z,h) for z in Z1])==m

    def br(b,u,c,v):
        return add(scale(val(u,c),v),scale(val(v,b),u))

    def lifted(b,u):
        # z is in Z; u is the covector in the new coordinates Z1.
        z = step(u,t)
        q = val(h,b)
        w = scale(val(z,a),x)
        out = {b:add(scale(1^q,z),scale(q,w)),
               b^a:add(scale(q,z),scale(1^q,w))}
        return {i:y for i,y in out.items() if any(y)}

    zero = (0,)*n
    blocks = {b:weight(Z,b) for b in V}
    basis = [(b,u) for b in V for u in weight(Z1,b)]
    images = [lifted(b,u) for b,u in basis]
    assert rank([tuple(e for j in V for e in f.get(j,zero)) for f in images])==len(basis)
    for f in images:
        for i,y in f.items():
            assert i and val(y,i)==0 and rank(Z+[y])==m
    count = 0
    for i,j in combinations(range(len(basis)),2):
        b,u = basis[i]
        c,v = basis[j]
        expected = lifted(b^c,br(b,u,c,v))
        out = {}
        for r,y in images[i].items():
            for s,z in images[j].items():
                out[r^s] = add(out.get(r^s,zero),br(r,y,s,z))
        assert {k:y for k,y in out.items() if any(y)}==expected
        count += 1

    # For 38 the left kernel of the bracket projection equals I_b(U).
    # In this family it is the kernel of the two evaluations c and w.
    for b,c,w in triples:
        for i,j,k in ((b,c,w),(c,w,b),(w,b,c)):
            F = [[val(br(i,u,j,v),k) for v in blocks[j]] for u in blocks[i]]
            G = [[val(u,j),val(u,k)] for u in blocks[i]]
            assert rank(F)==rank(G)==rank([p+q for p,q in zip(F,G)])==2
    print(f"S(Z) n={n}, d={m-1}, dim={len(basis)}: {count} brackets; {3*len(triples)} kernels OK")


if __name__=="__main__":
    for parameters in [(4,3),(4,4),(5,4)]:
        check(*parameters)
