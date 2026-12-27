"""Ordinary invariants for the examples in note 234."""
from functools import lru_cache
from eight_table import Table8, add, examples, total
from check_global_eight import check_growth


class Elimination:
    def __init__(self, E):
        self.F = E.F
        self.inv = E.inv
        self.rows = {}

    def subtract(self, r, a, row):
        for i,b in row.items():
            add(r,i,self.F[a][b])

    def reduce(self, r):
        r = r.copy()
        for i in sorted(self.rows,reverse=True):
            if i in r:
                self.subtract(r,r[i],self.rows[i])
        return r

    def insert(self, r):
        while r:
            i = max(r)
            if i not in self.rows:
                a = self.inv[r[i]]
                self.rows[i] = {j:self.F[a][v] for j,v in r.items()}
                return
            self.subtract(r,r[i],self.rows[i])


def invariants(E, ad):
    F, n = E.F, E.s+1
    t = Elimination(E)
    for i in range(n,len(ad)):
        for j in range(n,i):
            if E.wt[i] == E.wt[j]:
                t.insert(ad[i][j].copy())
    assert len(t.rows)==3
    L = list(t.rows.values()) + [{i:1} for i in range(n,len(ad))]
    witness = [E.idx['X',1<<b,0] for b in range(E.s)] + [E.idx['V',0,0]]
    sq = []
    for i in range(len(ad)):
        r = {}
        for b,w in enumerate(witness):
            add(r,b,total(F[f][ad[i][u].get(w,0)] for u,f in ad[i][w].items()))
        sq.append(t.reduce(r))
    root = {F[a][a]:a for a in range(len(F))}
    first, psi = Elimination(E), Elimination(E)

    def chi(row):
        r = {}
        for i,c in row.items():
            t.subtract(r,F[c][c],sq[i])
        return {k:root[a] for k,a in r.items()}

    for x in L:
        first.insert(chi(x))
        r = {}
        for b,y in enumerate(L):
            v = {}
            for i,f in x.items():
                for j,g in y.items():
                    t.subtract(v,F[f][g],ad[i][j])
            for k,c in chi(v).items():
                r[b*n+k]=c
        psi.insert(r)
    return len(L),len(first.rows),len(psi.rows)


def witness(s, spec):
    if spec[0] == 'E':
        return examples(s, spec[1])
    template = examples(s,0)
    F, x = template.F, template.lam
    def power(i):
        y = x
        for _ in range(i):
            y = [F[a][a] for a in y]
        return [a ^ b for a,b in zip(x,y)]
    if spec[0] == 'C':
        mu = power(1)
        eta = [a ^ (a & 1) for a in x]
        return Table8(F,x,mu,[[0]*4 for _ in x],[F[m][a] for m,a in zip(mu,eta)])
    family,i,j,k = spec
    mu = power(i)
    if family == 'A':
        nu = [[a,0,b,0] for a,b in zip(power(j),power(k))]
        sigma = power(0)
    else:
        assert family == 'B'
        eta = power(j)
        nu = [[l,r,F[a][a],F[b][b]^b]
              for l,r,a,b in zip(power(1),power(k),mu,eta)]
        sigma = [F[a][b] for a,b in zip(mu,eta)]
    return Table8(F,x,mu,nu,sigma)


def verify(s, spec, expected):
    E = witness(s,spec)
    E.lower = lru_cache(maxsize=None)(E.lower)
    E.mixed = lru_cache(maxsize=None)(E.mixed)
    a = E.brackets()
    E.lower.cache_clear()
    E.mixed.cache_clear()
    d,g,r = invariants(E,a)
    assert d == 8*(1 << (s+1))-5
    assert (g,r)==expected and g==check_growth(E,a)
    print('n =',s+1,'parameters =',spec,'(dim, growth, rank) =',(d,g,r),flush=True)


cases = {
    4: {
        ('A',1,0,0):(1,8),
        ('A',3,0,0):(1,12),
        ('E',2):(1,14),
        ('A',2,0,0):(2,14),
        ('A',2,3,0):(2,18),
        ('E',1):(2,21),
    },
    5: {
        ('A',1,0,0):(1,8),
        ('A',4,0,0):(1,12),
        ('C',):(1,14),
        ('A',2,0,0):(2,14),
        ('A',1,2,3):(2,18),
        ('E',1):(2,21),
        ('A',1,3,4):(3,19),
        ('A',2,3,4):(3,21),
        ('B',2,3,2):(3,26),
    },
}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    for s,records in cases.items():
        assert len(set(records.values())) == len(records)
        for spec,expected in records.items():
            verify(s,spec,expected)
