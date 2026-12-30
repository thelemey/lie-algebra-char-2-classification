"""Sample tables, all Jacobi triples and ordinary second cohomology. Note 273.
The examples have weights 1,2,3 in GF(8). Run in the classification-process directory.
"""
from drift273 import T,R,X,s,d,drifts,action,generate,basic,I,W,mul,inv,add,combine
from series268 import power
from model124 import export,combinations,rank
from indep252 import test

def table(mode,eps,par):
    E=drifts()[mode]
    H=action(E)
    P={ij:generate(H,mode,*ij) for ij in basic}
    V=[[{} for _ in range(252)]for _ in range(252)]
    def pair(i,j,y):
        V[i][j]=V[j][i]=y
    for i,j in combinations(I,2):
        pair(i,j,T[0][i][j])
    U=[0,0,par,par]
    S=[0,eps&1,eps>>1,(eps&1)^(eps>>1)]
    off=[0,60,124,188]
    for a in (1,2,3):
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
        for b in range(a+1,4):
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

def sample(m,g,u,path):
    V=table(m,g,u)
    count=0
    for i,j,k in combinations(range(252),3):
        v=combine(V[i][j],V[k])
        add(v,combine(V[j][k],V[i]))
        add(v,combine(V[k][i],V[j]))
        assert not v,(i,j,k,v)
        count+=1
    assert count==2635500
    print(m,g,u,count)
    export(V,path)
    return test(path)

if __name__=="__main__":
    for m in [0,1]:
        for g in [0,2]:
            sample(m,g,1,'example273_%s_%s.txt'%(m,g))
