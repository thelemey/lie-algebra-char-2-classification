"""Checks for 229-233. Run python3 check_global_eight.py from this directory.
Python 3.9+ and g++ with C++17 are needed. No stored tables are read.
"""
from itertools import product
from pathlib import Path
import subprocess
import tempfile

from eight_table import examples, total
from graded124 import index
from model59 import addto, mul, inv, Rows
from orbit124 import plus, scale
from ordinary124 import square_coefficients
from lifts124 import compute, product_into


def check_quadric(terms):
    # Rows are linear / quadratic polynomials in the original 12 parameters.
    # This calculation uses the actual x_1 in 220, before fixing sigma_d.
    def select(forms, i):
        return plus(*(forms[b] for b in range(3) if i >> b & 1))

    def times(f, g):
        out = {}
        product_into(out, f, g, True)
        return out

    def P(j, a, r, c):
        return terms[1][index['x',j,0]][index['v',a,r]].get(index['v',a ^ j,c],{})

    Q = square_coefficients(terms, index['x',1,0], 4)
    V = [square_coefficients(terms,index['v',0,r],2) for r in range(4)]
    mu = [{}, {(0,):1}, {(1,):1}, {}]
    omega, sigma, coords = {}, {0:{}}, []
    for j in range(1,8):
        v = [select(x,j) for x in V]
        m = select(mu,j)
        # Subtract the Y correction making P_{j,0}=A(j)/j.
        # Its tau is the sum of the two indicated diagonal entries.
        t = plus(P(j,0,0,0),P(j,0,2,2))
        def jp(i):
            return plus(scale(plus(P(j,i,0,0),P(j,0,0,0)),j),scale(t,i))
        sj = sigma[j] = scale(jp(1),j)
        for i in range(8):
            omega[j,i] = plus(jp(i),scale(select(mu,i),j ^ 1),scale(jp(1),i))
            for r,c in product(range(4), repeat=2):
                diff = plus(P(j,i,r,c),P(j,0,r,c))
                assert diff == (plus(P(j,i,0,0),P(j,0,0,0)) if r == c else {})
        lhs = plus(times(sj,sj),times(sj,m),times(v[0],v[1]),times(v[2],v[3]))
        rhs = scale(plus(select(Q,j),times(m,m)),mul[j][j ^ 1])
        assert lhs == rhs
        if j in (2,4):
            coords.extend([m]+v)
    for (j,i), v in omega.items():
        assert v == plus(sigma[j],sigma[i],sigma[j ^ i])
        assert not i or not j or (v == omega[i,j])
        for a in range(8):
            assert omega[j,i ^ a] == plus(v,omega[j,a])
    coords += [omega[2,4],plus(sigma[4], scale(sigma[2],mul[mul[4][5]][inv[mul[2][3]]]))]
    rows = Rows()
    for row in coords:
        assert rows.insert({m[0]:c for m,c in row.items()})
    print("F8 coordinate ring: rank 12, 56 polarizations, 7 square identities",flush=True)


def check_axes(E):
    F, l, mu, sigma = E.F,E.lam,E.mu,E.sigma
    assert any(mu)
    for j in E.nonzero:
        for i in E.P:
            b = F[l[i]][E.inv[l[j]]]
            L = F[b][b ^ 1]
            v = [x ^ F[b][y] for x,y in zip(E.nu[i],E.nu[j])]
            m = mu[i] ^ F[b][mu[j]]
            s = sigma[i] ^ F[b][E.omega[i][j]] ^ F[F[b][b]][sigma[j]] ^ F[L][mu[j]]
            f = F[v[0]][v[1]] ^ F[v[2]][v[3]] ^ F[s][m ^ s]
            assert f == F[L][F[F[l[j]][l[j]]][E.Q[j,i]] ^ F[m][m]]
            if i:
                assert s == F[F[b][b]][F[l[j]][E.p[i][j] ^ E.p[j][j]]]


def row_rank(F, rows):
    pivots = {}
    for row in rows:
        for i, t in enumerate(row):
            a = row[i]
            if not a:
                continue
            if i not in pivots:
                inva = F[a].index(1)
                pivots[i] = [F[inva][x] for x in row]
                break
            row = [x ^ F[a][y] for x,y in zip(row,pivots[i])]
    return len(pivots)


def check_growth(E, ad):
    F = E.F
    def square(e,b):
        x = E.idx['V',b,0]
        return total(F[a][ad[e][y].get(x,0)] for y,a in ad[e][x].items())

    def row(f):
        return [f[1<<b] for b in range(E.s)]
    H = [row(E.lam),row(E.mu)]
    squares = []
    for e in range(E.s+1,len(ad)):
        c = square(e,0)
        squares.append([square(e,1<<b) ^ c for b in range(E.s)])
    diag = [[F[a][a] for a in r] for r in H]
    g = row_rank(F,H+diag+squares)-2
    z = next(j for j in E.nonzero if E.mu[j])
    eta = [F[o][E.inv[E.mu[z]]] for o in E.omega[z]]
    kappa = [F[x][x] ^ x for x in eta]
    predicted = row_rank(F,H+diag+[row(x) for x in zip(*E.nu)]+[row(E.R),row(kappa)])-2
    assert g == predicted and 1 <= g <= 4
    return g


def run():
    if not __debug__:
        raise RuntimeError("Run without -O")
    check_quadric(compute())
    with tempfile.TemporaryDirectory(dir='.') as folder:
        exe = Path(folder).resolve()/'check'
        subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra','check_eight_table.cpp',
                        '-o',str(exe)],check=True)
        for s,variant in product((4,5),range(3)):
            E = examples(s,variant)
            check_axes(E)
            a = E.brackets()
            g = check_growth(E,a)
            print(f"F{1<<s}, example {variant}, first growth {g}, {E.m*(E.m-1)} axis checks",
                  flush=True)
            data = Path(folder)/'table'
            E.write(a,data)
            with data.open('r') as f:
                subprocess.run([str(exe)],stdin=f,check=True)


if __name__ == '__main__':
    run()
