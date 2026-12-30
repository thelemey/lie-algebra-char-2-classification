"""Finite representative list from note 248. Run without -O in classification-process."""
from itertools import combinations
from functools import lru_cache
from eight_table import Table8, total
from eight_marked import ground, partitions


def groups(p):
    """Match the first part or leave it alone. Equal parts are interchangeable."""
    if not p:
        yield ()
        return
    for g in groups(p[1:]):
        if len(g)<3:
            yield tuple(sorted(((p[0],),)+g, reverse=True))
    for j in range(1,len(p)):
        for g in groups(p[1:j]+p[j+1:]):
            if len(g)<3:
                yield tuple(sorted(((p[0],p[j]),)+g, reverse=True))


def labels(n):
    for b in range(1,7):
        for p in partitions(n-2,b):
            yield from sorted(set(groups(p)))


def name(key):
    return '|'.join('.'.join(map(str,g)) for g in key)


def model(key,F=None):
    assert 1 <= len(key) <= 3 and all(len(g) in (1,2) and min(g)>0 for g in key)
    h = sum(map(sum,key))
    assert h>=2
    if F is None:
        F = ground(h+1)
    assert len(F) == 1<<(h+1)
    lam = list(range(len(F)))
    mu, nu, sigma = [0]*len(F), [], []
    for z in lam:
        y, v, s = z, [], 0
        for g in key:
            ends = []
            for length in g:
                for _ in range(length):
                    y = F[y][y]
                ends.append(y^z)
            if len(ends)==2:
                s ^= F[ends[0]][ends[1]]
            else:
                ends.append(0)
            v.extend(F[u][u] for u in ends)
        nu.append((v[:2*(len(key)-1)]+[0]*4)[:4])
        sigma.append(s)
    return Table8(F,lam,mu,nu,sigma)


def verify():
    from classify_eight import rank
    for n in range(4,9):
        ls = list(labels(n))
        assert len(ls)==len(set(ls))
        for key in ls:
            E = model(key)
            bs = [1<<i for i in range(1,n-1)]
            X = [E.F[i][i]^i for i in bs]
            W = [X,[E.R[i] for i in bs]] + list(zip(*(E.nu[i] for i in bs)))
            assert rank(E.F,W) == sum(map(len,key))
            om = [[E.omega[i][j] for i in bs] for j in bs]
            assert rank(E.F,om) == 2*sum(len(g)==2 for g in key)
        print(n,len(ls),flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    verify()
