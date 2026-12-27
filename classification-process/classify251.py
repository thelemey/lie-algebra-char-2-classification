"""Ordinary classes for rank five in notes 235-238.

Usage: classify(F, lam, mu, nu, sigma). Inputs match eight_table.Table8.
F is a multiplication table for a finite field of characteristic two in a
binary basis with unit 1. Classes are over the algebraic closure, not the
finite ground field. No 251-dimensional bracket table is needed.
"""
from typing import NamedTuple
from eight_table import total


class Class251(NamedTuple):
    family: str
    witness: tuple
    growth: int
    psi: int


def rank(rows, F):
    pivots = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            c = v[i]
            if not c:
                continue
            if i not in pivots:
                d = F[c].index(1)
                pivots[i] = [F[d][x] for x in v]
                break
            v = [x ^ F[c][y] for x,y in zip(v,pivots[i])]
    return len(pivots)


def classify(F, lam, mu, nu, sigma):
    labels = range(16)
    if not (len(lam)==len(mu)==len(nu)==len(sigma)==16 and
            all(len(x)==4 for x in nu) and len(set(lam))==16 and lam[1]==1):
        raise ValueError("Expected 16 labels, injective lambda with lambda[1]=1, and 4 columns of nu")
    for row in [lam,mu,sigma,*zip(*nu)]:
        if not all(isinstance(z,int) and 0<=z<len(F) for z in row):
            raise ValueError("Invalid field element")
    if mu[1] or any(nu[1]) or sigma[0] or sigma[1] or not any(mu):
        raise ValueError("Use the normalization at 1 in note 230, with nonzero mu")

    def additive(row):
        return all(row[i] == total(row[1<<b] for b in range(4) if (i>>b)&1)
                   for i in labels)

    columns = list(zip(*nu))
    if not all(additive(v) for v in [lam,mu,*columns]):
        raise ValueError("lambda, mu and the columns of nu must be additive")
    omega = [[sigma[i]^sigma[j]^sigma[i^j] for i in labels] for j in labels]
    if any(omega[1]) or not all(additive(r) for r in omega):
        raise ValueError("sigma must be quadratic on the quotient by 1")
    X = [F[v][v]^v for v in lam]
    R = [0]*16
    for i in range(2,16):
        a,b,c,d = nu[i]
        l = F[a][b] ^ F[c][d] ^ F[sigma[i]][sigma[i]^mu[i]]
        R[i] = F[l][F[X[i]].index(1)]
    if not additive(R):
        raise ValueError("No additive R in the global identity of note 230")

    j = next(i for i,v in enumerate(mu) if v)
    eta = [F[F[mu[j]].index(1)][o] for o in omega[j]]
    if any(omega[a][b] != (F[mu[a]][eta[b]]^F[mu[b]][eta[a]])
           for a in labels for b in labels):
        raise ValueError("omega is not mu wedge eta")
    rows = [X,mu,*columns]
    d = rank(rows,F)
    g = rank(rows+[[F[v][v] for v in mu],[F[v][v]^v for v in eta]],F)-1
    if g not in (1,2):
        raise ValueError("Unexpected dimension of the first growth space")
    if any(eta):
        return (Class251("V",("E",2),1,14) if g==1
                else Class251("VI",("E",1),2,21))
    if d==1:
        return Class251("I",("A",1,0,0),1,8)
    if d==3:
        return Class251("IV",("A",2,3,0),2,18)
    return (Class251("II",("A",3,0,0),1,12) if g==1
            else Class251("III",("A",2,0,0),2,14))


if __name__ == '__main__':
    from eight_ranks import cases, witness
    for key in cases[4]:
        E = witness(4,key)
        result = classify(E.F,E.lam,E.mu,E.nu,E.sigma)
        assert result.witness == key
        print(result)
