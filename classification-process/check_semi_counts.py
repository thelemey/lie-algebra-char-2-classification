"""Small independent checks for Notes 193-195. Standard library only."""
from functools import reduce
from itertools import product
from operator import xor
from check_semisimple126 import M, sq, inv, sqrt
from check_semi_invariants import span


def partitions(m, s, start=1):
    if s == 0:
        if m == 0:
            yield ()
        return
    for i in range(start, m // s + 1):
        for rest in partitions(m-i, s-1, i):
            yield (i,)+rest


def count(m):
    groups = {s: list(partitions(m, s)) for s in range(2, 7)}
    # Count distinct marked lengths, without ordering equal parts.
    q = {s:sum(len(set(p)) for p in P) for s,P in groups.items()}
    y = {s:sum(p.count(1)>=2 for p in groups[s]) for s in (3,4)}
    assert (q[2],q[3],y[3],y[4]) == (m-1,(m-1)**2//4,1,(m-2)//2)
    for s in range(2,7):
        assert q[s] == sum(1 for i in range(1,m+1)
                           for p in partitions(m-i,s-1))
    first = 1+2*q[2]+q[3]
    zero = q[3]+y[3]+y[4]
    remaining_lower = q[3]+2*q[4]+q[5]+q[6]
    return first, zero, remaining_lower, first+zero+remaining_lower


def rank(rows):
    return len(span({i:x for i,x in enumerate(row) if x} for row in rows))


def dot(c,x):
    return reduce(xor,(M[t][y] for t,y in zip(c,x)),0)


def F(x):
    return tuple(map(sq,x))


def units(N):
    return 2*len(N)-rank(N+list(map(F,N)))


def admissible(A):
    return all(reduce(xor,(x for i,x in enumerate(A) if b>>i&1),0) not in (0,1)
               for b in range(1,1<<len(A)))


def lift(A,z,N,s):
    # Find c+c^[2] annihilating the squared plane, with c supported on two entries.
    roots = {}
    for x in range(256):
        roots.setdefault(sq(x)^x,[]).append(x)
    for h in range(1,s-1):
        for v in range(2,256):
            k = M[sq(v)^v][sq(M[A[h]][inv[A[0]]])]
            for u in roots.get(k,[]):
                c = tuple(u if i==0 else v if i==h else 0 for i in range(len(A)))

                def i_map(x):
                    return x+(dot(c,x),)

                def j_map(x):
                    return x+(sqrt[dot(c,F(x))],)

                D = list(map(i_map,N))
                if not admissible(i_map(A)) or units(D) != units(N)-1:
                    continue
                assert i_map(A) == j_map(A) and i_map(z) == j_map(z)
                assert rank(D+[i_map(A),i_map(z),F(i_map(A)),F(i_map(z))]) == s
                d = tuple(x^sq(x) for x in A)
                assert i_map(d) == tuple(x^sq(x) for x in i_map(A))
                assert all(F(j_map(tuple(sqrt[b] for b in x))) == i_map(x) for x in N)
                return i_map(A),i_map(z),D
    raise AssertionError("Extension not found")


def check_extension(s):
    A = tuple(1<<(i+1) for i in range(s))
    N = [tuple(int(i==j) for j in range(s)) for i in range(s)]
    z = N[-1]
    assert admissible(A) and rank([A,z]) == 2
    dims = [units(N)]
    for _ in range(s-2):
        A,z,N = lift(A,z,N,s)
        dims.append(units(N))
    assert dims == list(range(s,1,-1))
    print("s, dimensions of U, extended A:",s,dims,A)


if __name__ == "__main__":
    for s in (3,4):
        check_extension(s)
    print("n: Note 185, Note 194, residual lower, semisimple lower")
    for m in range(3,31):
        values = count(m)
        if m <= 10:
            print(m+2,values)
    assert count(3) == (6,2,1,9) and count(4) == (9,4,4,17)
    assert 10+count(3)[-1] == 19 and 29+count(4)[-1] == 46
