"""Automorphisms in Note 262. The eight representatives are ordered as in 258."""
from model124 import read_even, add, combine, bracket, rank, put, mul, std, combinations
from functools import reduce
from operator import xor
import sys

correction = {10: {13: {10: 1}, 29: {26: 1}, 44: {41: 1}},
 11: {12: {11: 1}, 28: {27: 1}, 43: {42: 1}},
 12: {11: {12: 1}, 27: {28: 1}, 42: {43: 1}},
 13: {10: {13: 1}, 26: {29: 1}, 41: {44: 1}},
 14: {19: {14: 1}, 28: {26: 4}, 46: {45: 3, 49: 1}, 50: {45: 5, 49: 3}},
 15: {18: {15: 1}, 27: {29: 4}, 45: {46: 3, 50: 1}, 49: {46: 5, 50: 3}},
 16: {21: {16: 1}, 27: {26: 4}, 48: {47: 3, 51: 1}, 52: {47: 5, 51: 3}},
 17: {20: {17: 1}, 28: {29: 4}, 47: {48: 3, 52: 1}, 51: {48: 5, 52: 3}},
 18: {15: {18: 1}, 29: {27: 7}, 46: {45: 2, 49: 1}, 50: {45: 4, 49: 2}},
 19: {14: {19: 1}, 26: {28: 7}, 45: {46: 2, 50: 1}, 49: {46: 4, 50: 2}},
 20: {17: {20: 1}, 29: {28: 7}, 48: {47: 2, 51: 1}, 52: {47: 4, 51: 2}},
 21: {16: {21: 1}, 26: {27: 7}, 47: {48: 2, 52: 1}, 51: {48: 4, 52: 2}},
 31: {4: {31: 1}, 10: {43: 1}, 18: {46: 2, 50: 1}},
 32: {5: {32: 1}, 13: {43: 1}, 21: {47: 2, 51: 1}}}
reps = [{(0, 26): 1, (2, 14): 2, (3, 10): 2, (4, 16): 2},
 {(0, 27): 1, (3, 11): 2, (4, 21): 5, (5, 18): 5, (6, 11): 7},
 {(0, 28): 1, (1, 20): 5, (2, 19): 5, (3, 12): 2, (6, 12): 7},
 {(0, 29): 1, (1, 17): 2, (3, 13): 2, (5, 15): 2},
 {(1, 47): 1,
  (2, 46): 1,
  (6, 43): 1,
  (7, 28): 4,
  (8, 28): 2,
  (12, 22): 2,
  (12, 23): 1,
  (15, 32): 3,
  (15, 36): 3,
  (16, 31): 3,
  (16, 35): 3,
  (19, 32): 2,
  (19, 36): 2,
  (20, 31): 2,
  (20, 35): 2},
 {(1, 48): 1,
  (5, 46): 1,
  (6, 44): 1,
  (7, 29): 4,
  (8, 29): 2,
  (13, 22): 2,
  (13, 23): 1,
  (15, 33): 3,
  (15, 37): 3,
  (17, 31): 3,
  (17, 35): 3,
  (19, 33): 2,
  (19, 37): 2,
  (21, 31): 2,
  (21, 35): 2},
 {(2, 45): 1,
  (4, 47): 1,
  (6, 41): 1,
  (7, 26): 4,
  (8, 26): 2,
  (10, 22): 2,
  (10, 23): 1,
  (14, 32): 3,
  (14, 36): 3,
  (16, 30): 3,
  (16, 34): 3,
  (18, 32): 2,
  (18, 36): 2,
  (20, 30): 2,
  (20, 34): 2},
 {(3, 42): 1,
  (4, 52): 2,
  (5, 49): 2,
  (6, 42): 1,
  (7, 27): 4,
  (8, 27): 2,
  (11, 22): 2,
  (14, 33): 2,
  (14, 37): 2,
  (17, 30): 2,
  (17, 34): 2,
  (18, 33): 2,
  (18, 37): 2,
  (21, 30): 2,
  (21, 34): 2}]

def verify(source=False):
    G=read_even()
    V=range(59)
    for i,j in combinations(V,2):
        G[i][j].pop(59,None)
        G[j][i].pop(59,None)
    if source:
        from degree59 import reps as previous
        assert reps==[z for d,L in previous([r[:59] for r in G[:59]]) if d in (-1,1) for z in L]
    pairs=list(combinations(V,2))
    def code(i,j):
        return min(i,j)*60+max(i,j)
    p={}
    for l in V:
        assert put(p,{code(i,j):G[i][j][l] for i,j in pairs if l in G[i][j]})
    for l,w in enumerate(reps):
        # Record the index on a negative, non-leading column.
        assert put(p,{-1-l:1,**{code(i,j):c for (i,j),c in w.items()}})
        for i,j,k in combinations(V,3):
            s=0
            for x,y,z in ((i,j,k),(i,k,j),(j,k,i)):
                for h,v in G[x][y].items():
                    s ^= mul[v][w.get((min(h,z),max(h,z)),0)]
            assert not s
    def coords(w):
        while w and max(w)>=0:
            b=max(w)
            assert b in p
            add(w,p[b],w[b])
        return {-1-i:c for i,c in w.items()}
    for j in correction:
        D=G[j]
        Q=[correction[j].get(k,{}) for k in V]
        assert all(not combine(D[i],D) and not combine(Q[i],Q)
                   and combine(D[i],Q)==combine(Q[i],D) for i in V)
        # Interpolate f* : degree at most four, with identity at zero.
        effect=[]
        for t in (1,2,3,4):
            f=[]
            for i in V:
                y=std[i].copy()
                add(y,D[i],t)
                add(y,Q[i],mul[t][t])
                f.append(y)
            assert all(bracket(G,f[i],f[k])==combine(G[i][k],f) for i,k in pairs)
            cols=[{} for _ in V]
            for i,col in enumerate(f):
                for h,c in col.items():
                    cols[h][i]=c
            for l,z in enumerate(reps):
                y={code(a,b):c for (a,b),c in z.items()}
                for (a,b),c in z.items():
                    for r,cr in cols[a].items():
                        for s,cs in cols[b].items():
                            if r!=s:
                                add(y,{code(r,s):c},mul[cr][cs])
                v=coords(y)
                if t==1:
                    effect.append(v)
                assert v=={i:mul[mul[t][t]][u]for i,u in effect[l].items()}
        print(j,[(i,h,c)for i,row in enumerate(effect)for h,c in row.items()])
if __name__=="__main__":
    verify('--source' in sys.argv)
