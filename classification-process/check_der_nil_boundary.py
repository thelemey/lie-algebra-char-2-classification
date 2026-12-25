"""Small derivation systems for Notes 165 and 166. No external packages.

Rows are bitsets of the coefficients over F2. Only the degree-zero part
relative to the module grading is used.
"""
from itertools import combinations, product
from check_semisimple126 import br, dual, module, tensor
from check_nil_three_space import bits, total, W, S
from check_nil126 import build


def small_nonorthogonal():
    # A two-dimensional group of labels. e wedge v, e wedge w with (v,w)=1.
    mods = [None] + [module(0, v) for v in [(1,0,0,0), (0,1,0,0), (1,1,0,0)]]
    T = [[0 for _ in range(62)] for _ in range(62)]

    def idx(a, i):
        return 14+16*(a-1)+i

    for s, t in product(S, repeat=2):
        T[s][t] = total(1 << i for i in br[s][t])
    for a in range(1, 4):
        for i, j in product(S, W):
            for m, v in mods[a][i][j].items():
                if v:
                    T[i][idx(a,j)] ^= 1 << idx(a,m)
                    T[idx(a,j)][i] ^= 1 << idx(a,m)
                    T[idx(a,j)][idx(a,15-m)] ^= 1 << dual[i]
    seed = {(15 ^ (1 << i), 15 ^ (1 << (i ^ 1))): 1 for i in range(4)}
    for (i,j,k), v in tensor(mods[1], mods[2], seed).items():
        if v:
            x,y,z = idx(1,i),idx(2,j),idx(3,k)
            for s,t,r in [(x,y,z), (y,z,x), (z,x,y)]:
                q = 1 << (14+((r-14)^15))
                T[s][t] ^= q
                T[t][s] ^= q
    return T


def der0(T):
    n = len(T)
    m = (n-14)//16
    blocks = [range(14)] + [range(14+16*i, 30+16*i) for i in range(m)]
    g = {j:i for i,B in enumerate(blocks) for j in B}
    slot = {(i,j):s for s,(i,j) in enumerate(
        (p for B in blocks for p in product(B,repeat=2)))}
    assert all(not T[i][i] for i in range(n))
    echelon = {}
    for i, j in combinations(range(n), 2):
        assert T[i][j] == T[j][i]
        rows = {r:total(1 << slot[k,r] for k in bits(T[i][j]))
                for r in blocks[g[i]^g[j]]}
        for a,b in [(i,j),(j,i)]:
            for k in blocks[g[a]]:
                for r in bits(T[k][b]):
                    rows[r] ^= 1 << slot[a,k]
        for v in rows.values():
            while v:
                p = (v & -v).bit_length()-1
                if p not in echelon:
                    echelon[p] = v
                    break
                v ^= echelon[p]
    return len(slot), len(echelon), len(slot)-len(echelon)


if __name__ == "__main__":
    T = build()
    U = small_nonorthogonal()
    for i,j,k in combinations(range(62), 3):
        assert not total(U[x][s] for x,y,z in [(i,j,k),(j,k,i),(k,i,j)]
                         for s in bits(U[y][z]))
    for M, expected in [([row[:14] for row in T[:14]], (196,175,21)),
                        (U, (964,942,22)), (T, (1988,1964,24))]:
        ans = der0(M)
        assert ans == expected
        print("dimension", len(M), "unknowns, rank, dim Der_0:", ans)
