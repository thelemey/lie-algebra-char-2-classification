"""Explicit brackets in notes 228-233, over any finite field of characteristic two.

F is a multiplication table. Addition is bitwise xor. The weight index is an
integer mask; n-1 bits encode P and its high extra bit marks odd weights.
Inputs lam, mu, sigma, nu are lists on P, nu[i] a vector of length four.
Call Table8(F,lam,mu,nu,sigma).brackets() for the full envelope, using the
basis in table.names. The ordinary algebra uses all nonzero weights together
with t, lam and mu. Run the tests without -O.
"""
from functools import reduce
from itertools import combinations
from operator import xor


def total(items):
    return reduce(xor, items, 0)


def field(degree, modulus):
    n = 1 << degree
    assert n <= modulus < 2*n

    def times(a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a >= n:
                a ^= modulus
        return result

    F = [[times(a, b) for b in range(n)] for a in range(n)]
    assert all(len(set(row)) == n for row in F[1:])
    return F


def check_additive(row):
    assert all(row[i ^ j] == (a ^ b)
               for i, a in enumerate(row) for j, b in enumerate(row))


def add(row, i, v):
    result = row.get(i, 0) ^ v
    if result:
        row[i] = result
    else:
        row.pop(i, None)


def beta(u, v):
    return int(u ^ v == 1)


pairs = list(combinations(range(4), 2))
unit = tuple(int(i // 4 == i % 4) for i in range(16))
zero = (0,) * 16


def phi(u, v):
    return tuple((beta(u, c) if r == v else 0) ^ (beta(v, c) if r == u else 0)
                 for r in range(4) for c in range(4))


def plus(*matrices):
    return tuple(map(total, zip(*matrices)))


def scalar(v):
    return tuple(v if a else 0 for a in unit)


def tau(D):
    return D[0] ^ D[10]


class Table8:
    def __init__(self, F, lam, mu, nu, sigma):
        self.F = F
        self.lam, self.mu, self.nu, self.sigma = lam, mu, nu, sigma
        self.m = m = len(lam)
        self.s = s = m.bit_length() - 1
        self.P = P = range(m)
        self.nonzero = range(1, m)
        assert s >= 3 and m == (1 << s) and len(set(lam)) == m and lam[1] == 1
        assert len(mu) == len(nu) == len(sigma) == m and sigma[0] == sigma[1] == mu[1] == 0
        assert nu[1] == [0]*4 or nu[1] == (0,)*4
        for row in (lam, mu, *zip(*nu)):
            check_additive(row)
        self.inv = [0] + [F[a].index(1) for a in range(1, len(F))]
        self.omega = [[sigma[i] ^ sigma[j] ^ sigma[i ^ j] for i in P] for j in P]
        assert not any(self.omega[1])
        for row in self.omega:
            check_additive(row)
        self.R = [0]*m
        for i in self.nonzero:
            j, a, b = lam[i], mu[i], sigma[i]
            v, w, x, y = nu[i]
            val = F[v][w] ^ F[x][y] ^ F[b][b ^ a]
            if j != 1:
                self.R[i] = F[val][self.inv[F[j][j ^ 1]]]
            assert F[F[j][j ^ 1]][self.R[i]] == val
        check_additive(self.R)

        self.names = ([('T', 0, i) for i in range(s+1)] +
                      [(kind, j, a) for j in self.nonzero
                       for kind, a in [('X', 0), ('S', 0)] + [('Y', p) for p in pairs]] +
                      [(kind, j, a) for kind in ('V', 'M') for j in P for a in range(4)])
        self.idx = {a: i for i, a in enumerate(self.names)}
        self.even_count = s+1 + 8*(m-1)
        self.even = range(s+1, self.even_count)
        self.odd = range(self.even_count, len(self.names))
        self.wt = [i + (m if k in ('V','M') else 0) for k, i, _ in self.names]
        self.A, self.p, self.M, self.U, self.z, self.Q = {}, {}, {}, {}, {}, {}
        for j in self.nonzero:
            l, u, a, b = lam[j], self.inv[lam[j]], mu[j], sigma[j]
            A = [0]*16
            A[5] = A[15] = a
            for r in range(4):
                A[4*(r ^ 1)+r] = nu[j][r]
            self.A[j] = self.scale(A, u)
            p = self.p[j] = [F[u][F[1 ^ l][mu[i]] ^ self.omega[j][i] ^
                                     F[F[u][b]][lam[i]]] for i in P]
            self.z[j] = [F[u][mu[i]] ^ p[i] ^ F[F[u][F[u][a] ^ p[j]]][lam[i]]
                         for i in P]
            for i in P:
                self.M[j,i] = plus(self.A[j], scalar(p[i]))
            for i in P:
                t = F[lam[i]][u]
                dl = F[t][t ^ 1]
                o = self.omega[j][i]
                v = mu[i] ^ F[t][a]
                rr = (F[F[l][l]][self.R[i]] ^ F[F[lam[i]][l]][self.R[j]] ^ F[mu[i]][b] ^
                      F[a][o] ^ F[o][o] ^ F[dl][F[b][b]] ^ F[t][F[a][b]])
                q = F[F[u][u]][rr ^ F[dl][F[a][a]] ^ F[a][v] ^ F[v][v]]
                self.Q[j,i] = q
                self.U[j,i] = plus(self.mul(self.M[j,i ^ j], self.M[j,i]), scalar(q))
            check_additive([self.Q[j,i] for i in P])
            assert self.Q[j,j] == 0

    def scale(self, a, f):
        return tuple(self.F[f][v] for v in a)

    def mul(self, a, b):
        F = self.F
        return tuple(total(F[a[4*r+t]][b[4*t+c]] for t in range(4))
                     for r in range(4) for c in range(4))

    def lower(self, j, i, D):
        A, p = self.A[j], self.p[j][j]
        return plus(self.mul(A,D), self.mul(D,A), self.scale(D,p),
                    self.scale(plus(A, scalar(p ^ self.z[j][i])), tau(D)))

    def even_vector(self, j, x, D, s):
        out, mat = {}, [0]*16
        add(out, self.idx['X', j, 0], x)
        add(out, self.idx['S', j, 0], s)
        for u, v in pairs:
            c = D[4*u+(v ^ 1)]
            if c:
                out[self.idx['Y', j, (u,v)]] = c
                mat = plus(mat, self.scale(phi(u,v),c))
        assert tuple(mat) == D
        return out

    def action(self, e, y):
        kind, j, pair = self.names[e]
        layer, i, v = self.names[y]
        if kind == 'T':
            return {y: 1} if (self.wt[y] >> pair) & 1 else {}
        if kind == 'X':
            a, b = ((self.M[j,i], self.U[j,i]) if layer == 'V'
                    else (unit, self.M[j,i ^ j]))
        if kind == 'S':
            a, b = zero, (unit if layer == 'V' else zero)
        if kind == 'Y':
            D = phi(*pair)
            k = i ^ j if layer == 'V' else i
            d = self.F[self.inv[self.lam[j]]][self.lam[k]] if tau(D) else 0
            diag = plus(D, scalar(d))
            a, b = (diag, self.lower(j,i,D)) if layer == 'V' else (zero, diag)
        return {self.idx[t, i ^ j, r]: mat[4*r+v]
                for t, mat in [('V',a), ('M',b)] for r in range(4) if mat[4*r+v]}

    def mixed(self, i, u, h, v):
        F = self.F
        j = i ^ h
        l = self.lam[j]
        p = beta(u,v)
        D = plus(self.scale(phi(u,v),l), scalar(self.lam[i] if p else 0))
        c = F[l][self.M[j,i][4*(v ^ 1)+u]]
        if p:
            c ^= self.mu[i] ^ F[self.lam[i]][F[self.mu[j]][self.inv[l]]]
        return D, c

    def odd_pair(self, x, y):
        t, i, u = self.names[x]
        k, h, v = self.names[y]
        j, p = i ^ h, beta(u,v)
        F, L = self.F, self.lam
        if t == 'M' and k == 'V':
            return self.odd_pair(y,x)
        if j == 0:
            if not p or t == 'M':
                return {}
            diag = self.mu if k == 'V' else L
            row = {b: diag[1 << b] for b in range(self.s) if diag[1 << b]}
            add(row, self.s, diag[i])
            return row
        if t == 'M':
            return self.even_vector(j, 0, zero, L[j] if p else 0)
        if k == 'M':
            D, a = self.mixed(i,u,h,v)
            return self.even_vector(j,0,D,a)
        f = L[j] if p else 0
        G = [0]*16
        for c in range(4):
            D, d = self.mixed(h,v,i,c)
            m = plus(self.lower(j,i,D), scalar(d))
            for r in range(4):
                G[4*r+c] = m[4*r+u]
        T = plus(G,self.scale(self.M[j,h],f))
        D = plus(T,scalar(F[tau(T)][F[L[i]][self.inv[L[j]]]]))
        a = (F[L[h]][self.U[j,i][4*(v ^ 1)+u]] ^ F[L[i]][self.U[j,h][4*(u ^ 1)+v]] ^
             F[self.mu[h]][self.M[j,i][4*(v ^ 1)+u]] ^
             F[self.mu[i]][self.M[j,h][4*(u ^ 1)+v]])
        return self.even_vector(j,f,D,a)

    def brackets(self):
        F, idx = self.F, self.idx
        size = len(self.names)
        ad = [[{} for _ in range(size)] for _ in range(size)]

        def put(a,b,row):
            ad[a][b] = ad[b][a] = row

        for t in range(self.s+1):
            for e in self.even:
                if (self.wt[e] >> t) & 1:
                    put(t,e,{e:1})
        for x in self.odd:
            for e in range(self.even_count):
                put(e,x,self.action(e,x))
        for x,y in combinations(self.odd,2):
            put(x,y,self.odd_pair(x,y))

        def comm(x,y,w):
            r = {}
            for a,b in [(x,y),(y,x)]:
                for t,c in ad[a][w].items():
                    for u,d in ad[b][t].items():
                        add(r,u,F[c][d])
            return r

        for x,y in combinations(self.even,2):
            j = self.wt[x] ^ self.wt[y]
            if j == 0:
                def entry(i):
                    w = idx['V',i,0]
                    return comm(x,y,w).get(w,0)
                c = entry(0)
                row = {self.s:c} if c else {}
                for bit in range(self.s):
                    add(row,bit,entry(1 << bit) ^ c)
            else:
                col = [comm(x,y,idx['M',0,c]) for c in range(4)]
                f = col[0].get(idx['V',j,0],0)
                D = plus(tuple(col[c].get(idx['M',j,r],0) for r in range(4) for c in range(4)),
                         self.scale(self.M[j,j],f))
                d = comm(x,y,idx['V',0,0]).get(idx['M',j,0],0)
                d ^= F[f][self.U[j,0][0]] ^ self.lower(j,0,D)[0]
                row = self.even_vector(j,f,D,d)
            put(x,y,row)
        return ad

    def write(self, ad, path):
        with open(path, 'w') as stream:
            print(len(self.F), len(ad), self.s+1, file=stream)
            for row in self.F:
                print(*row, file=stream)
            print(*self.wt, file=stream)
            for a,b in combinations(range(len(ad)),2):
                row = ad[a][b]
                print(len(row), *(u for pair in row.items() for u in pair), file=stream)


def examples(s, variant):
    F = field(s, {3:11,4:19,5:37,6:67}[s])
    P = range(1 << s)
    sq = lambda a:F[a][a]
    lam = list(P)
    dl = [i ^ sq(i) for i in P]
    if variant == 0:
        return Table8(F,lam,dl,[[0]*4 for _ in P],[0]*len(P))
    mu = [sq(sq(i)) ^ i for i in P]
    if variant == 2:
        mu = [next(x for x in P if sq(x) == d) for d in dl]
    eta = [sq(x) for x in dl]
    R = [sq(sq(sq(i))) ^ i for i in P]
    nu = [[dl[i],R[i] ^ dl[i] ^ mu[i],sq(mu[i]),sq(eta[i]) ^ eta[i]] for i in P]
    sigma = [dl[i] ^ F[mu[i]][eta[i]] for i in P]
    return Table8(F,lam,mu,nu,sigma)
