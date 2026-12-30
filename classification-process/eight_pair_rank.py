"""Exact ranks of Psi for zero-mu tables, notes 248-249.
Python 3 without -O. Default: the one 122-dimensional witness.
Optional --all: the lists in ranks 4 to 6. No imported rank routine.
"""
import argparse
from functools import lru_cache

from eight_table import total
from eight_pairs import labels, name, model


def insert(pivots, x, F, inv):
    v = dict(x)
    while v:
        i = min(v)
        if i not in pivots:
            pivots[i] = {j:F[inv[v[i]]][c] for j,c in v.items()}
            return i
        a = v[i]
        for j,c in pivots[i].items():
            b = v.get(j,0) ^ F[a][c]
            if b:
                v[j] = b
            else:
                v.pop(j,None)
    return None


def matrix(E):
    """Rows x, columns (y, coordinate modulo kt+kf), entries [x,y]^[2]."""
    E.lower = lru_cache(maxsize=None)(E.lower)
    E.mixed = lru_cache(maxsize=None)(E.mixed)
    ad = E.brackets()
    E.lower.cache_clear()
    E.mixed.cache_clear()
    n = E.s+1
    F = E.F
    t = {n-1:1}
    f = {j:E.lam[1<<j] for j in range(E.s)}
    L = [t,f] + [{i:1} for i in range(n,len(ad))]
    assert len(L) == 8*(1<<n)-6
    # Compute each basis square from (ad x)^2 on odd weight vectors.
    odd = [E.idx['V',i,0] for i in E.P]
    sq = []
    for i in range(len(ad)):
        val = [total(F[c][ad[i][u].get(b,0)] for u,c in ad[i][b].items()) for b in odd]
        row = [val[0]^val[1<<j] for j in range(E.s)]
        for j in E.P:
            assert val[j] == val[0] ^ total(row[b] for b in range(E.s) if (j>>b)&1)
        sq.append([row[j]^F[row[0]][f[j]] for j in range(1,E.s)])
    for x in L:
        line = {}
        for j,y in enumerate(L):
            v = [0]*(n-2)
            for i,c in x.items():
                for h,d in y.items():
                    for u,z in ad[i][h].items():
                        p = F[F[c][d]][z]
                        for r,t0 in enumerate(sq[u]):
                            v[r] ^= F[F[p][p]][t0]
            for r,t0 in enumerate(v):
                if t0:
                    line[j,r]=t0
        yield line


def check(key, verbose=False):
    E = model(key)
    pivots, rows, cols = {}, [], []
    for i,row in enumerate(matrix(E)):
        j = insert(pivots,row,E.F,E.inv)
        if j is not None:
            rows.append(i)
            cols.append(j)
    if verbose:
        print("rows",rows)
        print("columns",cols)
    r = len(pivots)
    print(E.s+1,name(key),r,flush=True)
    if any(len(g)==2 for g in key):
        assert r>=21
    else:
        assert r=={1:10,2:15,3:17}[len(key)]
    if key==((1,1),):
        assert r==21
    return r


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--all',action='store_true')
    if p.parse_args().all:
        for n in range(4,7):
            for key in labels(n):
                check(key)
    else:
        check(((1,1),),True)
