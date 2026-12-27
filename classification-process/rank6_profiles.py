"""Ordinary invariants for the rank-six tables (notes 239 ff).
Run with python3 rank6_profiles.py in classification-process.
Requires a C++17 compiler. The construction uses no cached tables.
"""
from functools import lru_cache
from pathlib import Path
import tempfile
import subprocess

from eight_table import Table8, total
from eight_ranks import cases, witness, Elimination, invariants


def new_witness(name):
    if name == 'A234+':
        E = witness(5, ('A',2,3,4))
        return Table8(E.F,E.lam,E.mu,E.nu,E.mu)
    if name == 'D':
        E = witness(5, ('A',2,0,0))
        return Table8(E.F,E.lam,E.mu,E.nu,[E.mu[i] if i&2 else 0 for i in E.P])
    return witness(5,name)


def profile(E, ad):
    # Diagonal entries on all odd weights are affine functions. Subtract
    # their value at 0 to recover the linear part without even witnesses.
    F, n = E.F, E.s+1
    assert n == 6 and len(ad)==510
    H = Elimination(E)
    for i in range(n,len(ad)):
        for j in range(n,i):
            if E.wt[i] == E.wt[j]:
                H.insert(ad[i][j].copy())
    assert len(H.rows)==3
    L = list(H.rows.values()) + [{i:1} for i in range(n,len(ad))]
    odd = [E.idx['V',i,0] for i in E.P]
    sq = []
    for i in range(len(ad)):
        val = [total(F[c][ad[i][u].get(b,0)] for u,c in ad[i][b].items()) for b in odd]
        row = [val[0]^val[1<<b] for b in range(E.s)] + [val[0]]
        for j in E.P:
            assert val[j] == val[0] ^ total(row[b] for b in range(E.s) if (j>>b)&1)
        sq.append({b:c for b,c in enumerate(row) if c})

    def squared_mod_L(row):
        out = {}
        for i,c in row.items():
            H.subtract(out,F[c][c],sq[i])
        return H.reduce(out)

    P1 = Elimination(E)
    for row in H.rows.values():
        P1.insert(row.copy())
    for x in L:
        P1.insert(squared_mod_L(x))

    # Modulo P1 the fourth power is computed by squaring any diagonal
    # representative of the previous image modulo L.
    def next_power(r):
        return P1.reduce({k:F[a][a] for k,a in r.items()})

    one,two = Elimination(E),Elimination(E)
    for x in L:
        r1,r2 = {},{}
        for j,y in enumerate(L):
            v = {}
            for a,c in x.items():
                for b,d in y.items():
                    H.subtract(v,F[c][d],ad[a][b])
            t = squared_mod_L(v)
            if t:
                for k,c in t.items():
                    r1[n*j+k]=c
                for k,c in next_power(t).items():
                    r2[n*j+k]=c
        # Coefficients were raised to the same power of Frobenius
        # throughout each matrix. This leaves its rank unchanged.
        one.insert(r1)
        two.insert(r2)
    return len(P1.rows)-3,len(one.rows),len(two.rows)


expected = {
    ('A',1,0,0): (1,8,8),
    ('A',4,0,0): (1,12,12),
    ('C',): (1,14,14),
    ('A',2,0,0): (2,14,8),
    ('A',3,0,0): (2,14,12),
    ('A',1,2,3): (2,18,12),
    ('E',1): (2,21,14),
    'D': (2,21,14),
    ('A',1,3,4): (3,19,0),
    ('A',2,3,4): (3,21,0),
    'A234+': (3,22,0),
    ('B',2,3,2): (3,26,0),
}


def build(E):
    E.lower = lru_cache(maxsize=None)(E.lower)
    E.mixed = lru_cache(maxsize=None)(E.mixed)
    ad = E.brackets()
    E.lower.cache_clear()
    E.mixed.cache_clear()
    return ad


def run():
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert set(cases[5]) <= set(expected)
    # 242 separates these two by e in D, not by a fourth numerical rank.
    assert expected[('E',1)] == expected['D']
    assert len(set(expected.values())) == len(expected)-1
    with tempfile.TemporaryDirectory(dir='.') as folder:
        exe = Path(folder).resolve()/'check'
        subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra','check_eight_table.cpp',
                        '-o',str(exe)],check=True)
        for name, target in expected.items():
            E = new_witness(name)
            ad = build(E)
            p = profile(E,ad)
            print(name,p,flush=True)
            assert target==p and invariants(E,ad)==(507,*p[:2])
            data = Path(folder)/'table'
            E.write(ad,data)
            with data.open('r') as stream:
                subprocess.run([str(exe)],stdin=stream,check=True)


if __name__ == '__main__':
    run()
