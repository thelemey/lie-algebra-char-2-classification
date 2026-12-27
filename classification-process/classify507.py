"""Recognize the 12 ordinary classes in the rank-six branch (note 243).

Inputs use the same normalized labels and binary field encoding as eight_table.
The output is a representative over the algebraic closure, not an isomorphism
matrix over the input field. classify_table accepts a validated Table8 object.
"""
from typing import NamedTuple
from eight_table import Table8, total
from classify251 import rank
from rank6_profiles import expected, build, profile, new_witness
from rank6_action import action_rank


class Class507(NamedTuple):
    witness: object
    growth: int
    psi1: int
    psi2: int


def from_invariants(g, psi1, psi2, action=None):
    """If the first three ranks tie, the action dimension is required."""
    key = g,psi1,psi2
    matches = [name for name,target in expected.items() if target==key]
    if not matches:
        raise ValueError("This triple is absent in the branch of note 243")
    if len(matches)==1:
        return Class507(matches[0],*key)
    if action not in (52,54):
        raise ValueError("For (2,21,14) provide action dimension 52 or 54")
    return Class507(('E',1) if action==52 else 'D',*key)


def classify_table(E, *, ad=None):
    """Only d=4 with omega=0 needs a full bracket computation."""
    if E.s!=5 or not any(E.mu):
        raise ValueError("This branch requires rank six and nonzero mu")
    F = E.F
    square = lambda row: [F[x][x] for x in row]
    X = [F[x][x]^x for x in E.lam]
    m = E.mu
    j = next(i for i,v in enumerate(m) if v)
    e = [F[E.inv[m[j]]][a] for a in E.omega[j]]
    if any(E.omega[a][b] != (F[m[a]][e[b]]^F[m[b]][e[a]])
           for a in E.P for b in E.P):
        raise ValueError("omega is not m wedge e")
    V = [X,m,*zip(*E.nu)]
    d = rank(V,F)
    D = V+[square(m),[F[c][c]^c for c in e]]
    g = rank(D,F)-1
    if any(e):
        if g==1:
            name = ('C',)
        elif g==2:
            name = ('E',1) if rank(D+[e],F)==3 else 'D'
        elif g==3:
            name = ('B',2,3,2)
        else:
            raise ValueError("Unexpected growth for nonzero omega")
    elif d==1:
        name = ('A',1,0,0)
    elif d==2:
        t = rank(V+[square(x) for x in V],F)-d
        name = {(1,1):('A',4,0,0),(2,1):('A',2,0,0),(2,2):('A',3,0,0)}[g,t]
    elif d==3:
        name = {2:('A',1,2,3),3:('A',1,3,4)}[g]
    elif d==4:
        triple = profile(E,build(E) if ad is None else ad)
        name = {(3,21,0):('A',2,3,4),(3,22,0):'A234+'}[triple]
    else:
        raise ValueError("Unexpected dimension of V")
    if expected[name][0]!=g:
        raise ValueError("Growth mismatch")
    return Class507(name,*expected[name])


def classify(F, lam, mu, nu, sigma):
    """Check note 230 and classify, without relying on Python assertions."""
    if len(lam)!=32 or len(mu)!=32 or len(nu)!=32 or len(sigma)!=32 or any(len(x)!=4 for x in nu):
        raise ValueError("Use 32 labels and 4 columns of nu")
    for row in [lam,mu,sigma,*zip(*nu)]:
        if not all(isinstance(z,int) and 0<=z<len(F) for z in row):
            raise ValueError("Invalid field element")
    if (len(set(lam))!=32 or lam[1]!=1 or not any(mu) or
            mu[1] or any(nu[1]) or sigma[0] or sigma[1]):
        raise ValueError("Use the normalization of note 230 with nonzero mu")
    def additive(row):
        return all(row[i]==total(row[1<<b] for b in range(5) if i>>b&1)
                   for i in range(32))
    if not all(additive(v) for v in [lam,mu,*zip(*nu)]):
        raise ValueError("lambda, mu and the columns of nu must be additive")
    for j in range(32):
        row = [sigma[i]^sigma[j]^sigma[i^j] for i in range(32)]
        if row[1] or not additive(row):
            raise ValueError("sigma must be quadratic on the quotient by 1")
    R = [0]*32
    for i in range(2,32):
        x = lam[i]
        a,b,c,d = nu[i]
        t = F[a][b]^F[c][d]^F[sigma[i]][sigma[i]^mu[i]]
        R[i] = F[t][F[F[x][x]^x].index(1)]
    if not additive(R):
        raise ValueError("R is not additive")
    return classify_table(Table8(F,lam,mu,nu,sigma))


def verify():
    if not __debug__:
        raise RuntimeError("Run without -O")
    for key, target in expected.items():
        E = new_witness(key)
        ad = build(E)
        triple = profile(E,ad)
        assert triple==target
        value = action_rank(E,ad)[-1] if triple==(2,21,14) else None
        numerical = from_invariants(*triple,action=value)
        predicted = classify_table(E,ad=ad)
        assert numerical==predicted and predicted.witness==key
        # Change the binary basis by a shear fixing 1, shift nu by l X
        # and sigma by c X. Use the public API, rebuilding from these inputs.
        F = E.F
        perm = [i ^ (2 if i & 4 else 0) for i in E.P]
        lam = [E.lam[i] for i in perm]
        X = [F[t][t]^t for t in lam]
        mu = [E.mu[i] for i in perm]
        nu = [[u^F[a][x] for u,a in zip(E.nu[i],(3,8,7,21))]
              for x,i in zip(X,perm)]
        sigma = [E.sigma[i]^F[13][x] for x,i in zip(X,perm)]
        assert classify(F,lam,mu,nu,sigma)==predicted
        print(numerical,'action',value,'coordinate changes OK',flush=True)


if __name__ == '__main__':
    verify()
