"""Read the ordinary class at mu=0 via the chain flag. Notes 248-251.
Run with python3 -B classify_pairs.py; no search through orbit representatives."""
from collections import Counter
from eight_table import total
from eight_pairs import labels, model
from classify_eight import changed, rank


def kernel(F, mat, h):
    """Basis of column vectors killed by the rows."""
    pivot = {}
    for r in mat:
        x = list(r)
        for i in range(h):
            if not x[i]:
                continue
            if i not in pivot:
                t = F[x[i]].index(1)
                pivot[i] = [F[t][a] for a in x]
                break
            x = [a^F[x[i]][b] for a,b in zip(x,pivot[i])]
    out = []
    for i in range(h):
        if i not in pivot:
            x = [int(i==j) for j in range(h)]
            for j in sorted(pivot,reverse=True):
                x[j] = total(F[a][b] for a,b in zip(x,pivot[j]))
            out.append(x)
    return out


def classify(E):
    if any(E.mu):
        raise ValueError('Use classify_eight for nonzero mu')
    F = E.F
    h = E.s-1
    bs = [1<<i for i in range(1,E.s)]
    root = {F[i][i]:i for i in range(len(F))}
    X = [F[E.lam[i]][E.lam[i]^1] for i in bs]
    W = [X,[E.R[i] for i in bs]] + list(zip(*(E.nu[i] for i in bs)))
    C = [[root[t] for t in row] for row in W]
    om = [[E.omega[i][j] for j in bs] for i in bs]
    assert rank(F,C+om)==rank(F,C)
    annC = kernel(F,C,h)
    J = []
    ann, dims = [], []
    for _ in range(h+1):
        # Ann(C intersect J) is the sum of the two annihilators.
        ann.append(annC+kernel(F,J,h))
        dims.append(rank(F,J))
        if dims[-1]==h:
            break
        J = W+[[F[x][x] for x in row] for row in J]
    assert dims[-1]==h
    widths = [v-u for u,v in zip(dims,dims[1:])]+[0]
    mult = [u-v for u,v in zip(widths,widths[1:])]
    def apply(a):
        return [total(F[x][y] for x,y in zip(a,col)) for col in zip(*om)]
    def dot(x,y):
        return total(F[a][b] for a,b in zip(x,y))
    images = [[apply(a) for a in A] for A in ann]
    ranks = [[rank(F,[[dot(x,y) for y in B] for x in A]) for B in ann]
             for A in images]
    result = []
    for i in range(len(mult)):
        for j in range(i+1):
            t = ranks[i][j]-ranks[i+1][j]-ranks[i][j+1]+ranks[i+1][j+1]
            if i==j:
                assert t%2==0
                t //= 2
            assert t >= 0
            result += [(i+1,j+1)]*t
            mult[i] -= t
            mult[j] -= t
    assert min(mult)>=0
    for i,k in enumerate(mult):
        result += [(i+1,)]*k
    assert 1 <= len(result) <= 3
    return tuple(sorted(result,reverse=True))


def count(h):
    # Cycle index computation, retain degrees up to h only.
    G = [0]+[1+i//2 for i in range(1,h+1)]
    def g2(i):
        return G[i//2] if i%2==0 else 0
    G2 = [sum(G[i]*G[j-i] for i in range(j+1)) for j in range(h+1)]
    cube = sum(G2[i]*G[h-i] for i in range(h+1))
    mix = sum(g2(i)*G[h-i] for i in range(h+1))
    tr = G[h//3] if h%3==0 else 0
    assert (G2[h]+g2(h))%2 == (cube+3*mix+2*tr)%6 == 0
    return G[h]+(G2[h]+g2(h))//2+(cube+3*mix+2*tr)//6


def verify():
    axes = 0
    for n in range(4,21):
        ls = list(labels(n))
        assert len(set(ls)) == len(ls) == count(n-2)
        print(n,len(ls),flush=True)
        if n>8:
            continue
        for key in ls:
            E = model(key)
            assert classify(E) == key
            if n<=7:
                for j in range(1,E.s):
                    assert classify(changed(E,1<<j,j+1))==key
                    axes += 1
    print('axis changes',axes)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    verify()
