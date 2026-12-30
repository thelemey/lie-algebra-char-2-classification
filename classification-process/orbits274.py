"""Four extra families in Note 274. Verify directly over GF(8)[t]."""
from auto272 import models, coords, pbr, inc, combine, dot, mul
from model124 import rank
# (table index, generator x, nonzero columns of C, source and target
# positions among (0,2,3,4,59), multiplier) for I+t ad x+t^2 C.
families = [(1,
  {1: 1, 91: 4},
  {26: {75: 2},
   30: {1: 1, 91: 4},
   34: {1: 1, 91: 4},
   41: {12: 1, 67: 3},
   42: {13: 1, 95: 3},
   45: {15: 1, 19: 1, 71: 3, 103: 2},
   49: {15: 2, 19: 3, 71: 6},
   55: {31: 1, 35: 1, 63: 3},
   76: {31: 3, 35: 3, 63: 5},
   80: {12: 3, 67: 5},
   84: {15: 3, 19: 7, 71: 5},
   88: {75: 5},
   104: {13: 3, 95: 5},
   108: {1: 3, 91: 7},
   120: {19: 4, 103: 6},
   123: {1: 4, 91: 6}},
  (0, 3, 5)),
 (1,
  {10: 1, 81: 3},
  {3: {10: 2, 81: 6},
   15: {32: 2, 36: 2, 65: 6},
   17: {30: 2, 34: 2, 77: 6},
   23: {41: 2, 80: 7},
   29: {39: 5, 61: 4},
   46: {57: 2, 64: 7},
   48: {55: 2, 76: 7},
   50: {57: 4, 64: 5},
   52: {55: 4, 76: 5},
   70: {57: 6, 64: 2},
   71: {32: 7, 36: 7, 65: 2},
   86: {41: 6, 80: 2},
   87: {10: 7, 81: 2},
   99: {55: 6, 76: 2},
   100: {30: 7, 34: 7, 77: 2},
   102: {41: 6, 80: 2},
   113: {30: 6, 34: 6, 77: 1},
   115: {10: 6, 81: 1}},
  (4, 2, 2)),
 (0,
  {0: 1, 122: 3},
  {26: {0: 1, 122: 3},
   41: {6: 6, 123: 7},
   45: {5: 3, 112: 1},
   47: {1: 3, 108: 7},
   49: {5: 6, 112: 2},
   51: {1: 6, 108: 5},
   53: {13: 3, 94: 1},
   54: {13: 6, 94: 2},
   55: {21: 3, 115: 1},
   57: {19: 3, 116: 1},
   60: {13: 6, 94: 2},
   62: {1: 6, 108: 5},
   64: {5: 6, 112: 2},
   67: {21: 6, 115: 2},
   69: {19: 6, 116: 2},
   78: {0: 3, 122: 5},
   80: {6: 7, 123: 5},
   90: {6: 7, 123: 5}},
  (0, 4, 1)),
 (0,
  {26: 1},
  {0: {26: 1},
   1: {47: 1, 51: 6},
   3: {41: 5},
   5: {45: 1, 49: 6},
   6: {41: 3},
   13: {53: 1, 54: 6},
   19: {57: 6},
   21: {55: 6}},
  (4, 0, 1))]
def verify(i,x,C,effect):
    T=models('minus')[0][i]
    L=coords(i)
    G=[]
    for j,row in enumerate(T):
        g={(j,0):1}
        for k,c in combine(x,row).items():inc(g,k,1,c)
        for k,c in C.get(j,{}).items():inc(g,k,2,c)
        G.append(g)
    for j,g in enumerate(G):
        for k in range(j):
            assert combine(T[j][k],G)==pbr(T,g,G[k])
        a={}
        for (u,m),t in g.items():
            for (v,n),s in G[u].items():
                inc(a,v,m+n,mul[s][t])
        assert a=={(j,0):1}
    src,dst,t=effect
    for j,r in enumerate(L):
        for k,g in enumerate(G):
            for m in (1,2):
                v=dot(r,{y:c for (y,n),c in g.items()if n==m})
                target=mul[t][L[dst].get(k,0)] if j==src and m==1 else 0
                assert v==target
    print(i,x,effect,'OK')
if __name__=='__main__':
    for record in families:verify(*record)
