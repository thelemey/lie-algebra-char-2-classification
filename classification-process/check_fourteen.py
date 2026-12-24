"""Check the local 14-dimensional normal forms of notes 13 and 14."""
from itertools import combinations
from random import Random
from check_thin import mul, inv, dot, xor

def test(rng, mode):
    V = range(1,8)
    while True:
        t = {i:rng.randrange(65536) for i in (1,2,4)}
        rho = rng.randrange(65536)
        if mode=="constant":
            t = {i:0 for i in t}
        if mode == "linear":
            rho = 0
        A = {a:rho^dot(t,a) for a in V}
        if all(A.values()):
            break
    def coords(a,b,c,s,t):
        out = {0:0, a:0, b:s, a^b:s, c:t, a^c:t,
               b^c:s^t, a^b^c:s^t}
        assert len(out) == 8
        return out
    def bracket(x,y,forced=None):
        a,P = x
        b,Q = y
        if not a or not b or a==b:
            return 0,{i:0 for i in range(8)}
        c = forced or next(i for i in V if i not in (a,b,a^b))
        u,v = P[b],Q[a]
        s = mul(u,v)
        h = mul(A[c],A[c]^rho)
        z = (mul(h,s,inv(A[a]),inv(A[b]))^mul(A[a^b],P[c],v,inv(A[a]))
             ^mul(A[a^b],Q[c],u,inv(A[b])))
        return a^b,coords(a^b,a,c,s,z)
    basis = []
    for a in V:
        b = next(i for i in V if i!=a)
        c = next(i for i in V if i not in (a,b,a^b))
        basis += [(a,coords(a,b,c,p,q)) for p,q in [(1,0),(0,1)]]
    for x,y in combinations(basis,2):
        a,P = x
        b,Q = y
        if a==b:
            continue
        r = bracket(x,y)
        for c in V:
            if c not in (a,b,a^b):
                assert r == bracket(x,y,c)
        assert bracket(x,r)[1]=={i:mul(P[b],P[b],v) for i,v in Q.items()}
    for x,y,z in combinations(basis,3):
        J = [bracket(bracket(f,g),h)[1] for f,g,h in ((x,y,z),(y,z,x),(z,x,y))]
        assert all(not xor(w[i] for w in J) for i in V), (mode,x,y,z,J)

if __name__ == "__main__":
    rng = Random(2026)
    for mode in ("constant","linear","affine"):
        for i in range(20):
            test(rng,mode)
        print(mode, "20 tables OK")
