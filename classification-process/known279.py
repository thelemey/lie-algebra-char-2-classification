"""Note 279. Rank six. Four models over GF(8).
The examples have all seven nonzero weights in GF(8). Run in the classification-process directory.
"""
from drift273 import T,R,X,s,d,drifts,action,generate,basic,I,W,mul,inv,add,combine
from series268 import power
from model124 import combinations,bracket,put
from twist270 import models,tables

def known(tag):
    """Negative table with U(x) given by the top bit; compare examples273."""
    mode=int(tag=="C")
    E=drifts()[mode]
    H=action(E)
    P={ij:generate(H,mode,*ij) for ij in basic}
    V=[[{} for _ in range(508)]for _ in range(508)]
    def pair(i,j,y):
        V[i][j]=V[j][i]=y
    for i,j in combinations(I,2):
        pair(i,j,T[0][i][j])
    U=[x>>2 for x in range(8)]
    S=[x//2%2 for x in range(8)] if tag=="M" else [0]*8
    off=[64*a-4 for a in range(8)]
    for a in range(1,8):
        i=S[a]
        o=off[a]
        theta=mul[U[a]][inv[a]]
        for x in I:
            for v in W:
                y={}
                add(y,R[i][x][v],power(a,s[x]))
                for l,c in E[x].items():
                    add(y,R[i][l][v],mul[theta][mul[c][power(a,s[l])]])
                pair(x,o+v,{o+k:t for k,t in y.items()})
        for u,v in combinations(W,2):
            y={l:mul[d[i]][mul[c][power(a,-s[l])]]for l,c in X[i][u][v].items()}
            add(y,combine(y,E),theta)
            pair(o+u,o+v,y)
        for b in range(a+1,8):
            delta=mul[a][U[b]]^mul[b][U[a]]
            for u in W:
                for v in W:
                    y={}
                    for l,p,q,r,h,t in P[i,S[b]][u][v]:
                        coeff=mul[mul[power(a,p)][power(b,q)]][mul[t][power(a^b,r)]]
                        for _ in range(h):coeff=mul[coeff][delta]
                        add(y,{off[a^b]+l:1},coeff)
                    pair(o+u,off[b]+v,y)
    return V


if __name__=="__main__":
    from model124 import export
    for tag in "ECM":
        print(tag,flush=True)
        export(known(tag),"table279_"+tag+".txt")
