"""Independent finite checks for 235-237. Run without -O from this directory.
The geometric dimension argument in 237 is not a finite-field enumeration.
"""
from functools import lru_cache
from pathlib import Path
import subprocess
import tempfile
from eight_table import add, field, total, Table8, examples
from classify251 import classify
from eight_ranks import cases, witness, invariants
from check_global_eight import check_growth


F = field(8, 0x11d)
inv = [0]+[r.index(1) for r in F[1:]]
sq = lambda x: F[x][x]
root = {sq(a):a for a in range(256)}
T = [a for a in range(256) if sq(sq(sq(sq(a))))==a]
assert len(T)==16
w = next(a for a in T if sq(sq(a)) ^ a ^ 1 == 0)
powers = [1,w,sq(w),F[w][sq(w)]]
embed = [total(x for h,x in enumerate(powers) if i>>h&1) for i in range(16)]
small = field(4,19)
assert all(embed[small[a][b]] == F[embed[a]][embed[b]] for a in range(16) for b in range(16))


def poly_basis(lam):
    # Polynomial of the binary image, via the factors T^2 + c T.
    u = [1]
    for i in (1,2,4,8):
        v = lam[i]
        val = 0
        for c in u:
            val ^= F[c][v]
            v = sq(v)
        assert val
        u = [a ^ b for a,b in zip([F[c][val] for c in u]+[0],[0]+[sq(c) for c in u])]
    A = root[root[u[3]]]
    B = root[u[3]]
    C = root[u[2]]
    return [[sq(t) for t in lam],
            [sq(sq(t)) ^ F[A][sq(t)] for t in lam],
            [sq(sq(sq(t))) ^ F[B][sq(sq(t))] ^ F[C][sq(t)] for t in lam]]


def normalized(lam,j):
    return [[v ^ F[F[r[j]][inv[lam[j]]]][t] for v,t in zip(r,lam)]
            for r in poly_basis(lam)]


def extend(basis):
    return [total(a for i,a in enumerate(basis) if j>>i&1) for j in range(16)]


def check_elementary():
    count = 0
    for j in range(1,16):
        l = embed[j]
        original = normalized(embed,j)
        for q in T:
            if q==0:
                continue
            roots = {sq(a)^F[a][q]:a for a in range(256)}
            basis = [roots[sq(x)^F[l][x]] for x in powers]
            f = extend(basis)
            if f[j]!=q:
                basis[(j&-j).bit_length()-1] ^= q
                f = extend(basis)
            assert f[j]==q and len(set(f))==16
            assert original == normalized(f,j)
            for x,y in zip(embed,f):
                r = F[x^y][inv[l]]
                assert F[l][sq(r)^r] == F[F[q^l][inv[l]]][y]
                count += 1
    print("Elementary transfer, J and multiplier identities:",count,flush=True)


def check_switch(E,ad):
    # Work in the scalar extension of the *actual* original table.
    def br(a,b):
        out = {}
        for i,p in a.items():
            for j,q in b.items():
                c = F[p][q]
                for h,y in ad[i][j].items():
                    add(out,h,F[c][embed[y]])
        return out

    def scaled(a,t):
        return {i:F[v][t] for i,v in a.items() if t and v}

    def linear_terms(ops):
        out = {}
        for a,b in ops:
            for i,t in a.items():
                add(out,i,F[b][t])
        return out

    def aug(a,kind,h):
        return total(t for i,t in a.items() if E.names[i][0]==kind and E.names[i][2]==h)

    P = range(16)
    mu = [embed[t] for t in E.mu]
    R = [embed[t] for t in E.R]
    Q = [embed[E.Q[1,i]] for i in P]
    # Use the linear complement with low bit zero, so the kernel maps to 0.
    artin = {sq(t)^t:t for t in range(0,256,2)}
    for u in embed[2:]+[1]:
        c = extend([0]+[artin[F[sq(u)][Q[i]]] for i in (2,4,8)])
        f = [embed[i]^c[i]^F[u][mu[i]] for i in P]
        if len(set(f))==16 and 1 not in c:
            break
    else:
        raise AssertionError("no open point")

    def V(i,h):
        b = F[u][Q[i]]
        return {k:v for k,v in [(E.idx['V',i,h],1^c[i]),(E.idx['V',i^1,h],c[i]),
                                  (E.idx['M',i,h],b),(E.idx['M',i^1,h],b)] if v}

    def M(i,h):
        return {k:v for k,v in [(E.idx['M',i,h],1^c[i]),(E.idx['M',i^1,h],c[i]),
                                  (E.idx['V',i,h],u),(E.idx['V',i^1,h],u)] if v}

    count = 0
    for j in range(1,16):
        x = ({E.idx['X',1,0]:1} if j==1 else
             scaled(br(V(0,0),V(j,1)),inv[f[j]]))
        raw = {}
        for i in P:
            for h in range(4):
                result = br(x,V(i,h))
                # Test the asserted weight and extract the action on the quotient.
                block = [[aug(result,t,b) for b in range(4)] for t in ('V','M')]
                assert result == linear_terms((ctor(i^j,b),block[t][b])
                       for t,ctor in enumerate((V,M)) for b in range(4))
                raw[i,h] = block[0]
                count += 1
                if j==1:
                    assert br(x,M(i,h)) == V(i^1,h)
                    assert result == scaled(M(i^1,h),Q[i])
        tau = raw[0,0][0] ^ raw[0,2][2]
        for i in P:
            diff = raw[0,0][0] ^ raw[i,0][0]
            assert all((raw[i,h][b] ^ raw[0,h][b]) == (diff if h==b else 0)
                       for h in range(4) for b in range(4))
            jp = F[f[j]][diff]^F[tau][f[i]]
            sigma = embed[E.sigma[j]] ^ F[u][R[j]]
            rhs = F[1^f[j]][mu[i]] ^ embed[E.omega[j][i]] ^ F[F[sigma][inv[f[j]]]][f[i]]
            assert jp == rhs, (j,i,jp,rhs)
    moved = classify(F,f,mu,[[embed[a] for a in v] for v in E.nu],
                     [embed[E.sigma[i]] ^ F[u][R[i]] for i in P])
    assert moved == classify(E.F,E.lam,E.mu,E.nu,E.sigma)
    return count


def exceptional():
    # Test all six families off the chosen list, especially degenerate H.
    E = examples(4,0)
    X = E.mu
    Y = [E.F[E.F[i][i]][E.F[i][i]] ^ i for i in E.P]
    roots = {E.F[i][i]:i for i in E.P}
    Z = [roots[d] for d in X]
    for j in range(6):
        mu = Y if j == 5 else X
        nu = [[0]*4 for _ in E.P]
        sigma = [0]*16
        for i in E.P:
            if j==0:
                nu[i]=[E.F[X[i]][l] for l in (2,7,9,13)]
                sigma[i]=E.F[3][X[i]]
            if j==1:
                nu[i][0]=E.F[X[i]][X[i]]
            if j in (2,3):
                nu[i][0]=Z[i]
            if j==3:
                nu[i][2]=Y[i]
            if j==4:
                sigma[i]=E.F[X[i]][i^(i&1)]
            if j==5:
                sigma[i]=E.F[Y[i]][(i>>1)&1]
        yield Table8(E.F,E.lam,mu,nu,sigma)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    check_elementary()
    with tempfile.TemporaryDirectory(dir='.') as folder:
        exe = Path(folder).resolve()/'check'
        subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra','check_eight_table.cpp',
                        '-o',str(exe)],check=True)
        initial = [(name, witness(4,name)) for name in cases[4]]
        initial += [(None, E) for E in exceptional()]
        for name,E in initial:
            pred = classify(E.F,E.lam,E.mu,E.nu,E.sigma)
            if name is not None:
                assert pred.witness == name
            expected = (pred.growth,pred.psi)
            assert cases[4][pred.witness] == expected
            if name is None:
                name = ("extra",pred.family)
            E.lower = lru_cache(maxsize=None)(E.lower)
            E.mixed = lru_cache(maxsize=None)(E.mixed)
            ad = E.brackets()
            dim,g,r = invariants(E,ad)
            assert dim==251 and (g,r)==expected and g==check_growth(E,ad)
            changes = check_switch(E,ad)
            print(name,"(growth, rank) =",(g,r),"changed action columns:",changes,flush=True)
            data = Path(folder)/'table'
            E.write(ad,data)
            with data.open('r') as stream:
                subprocess.run([str(exe)],stdin=stream,check=True)
            E.lower.cache_clear()
            E.mixed.cache_clear()


if __name__ == '__main__':
    main()
