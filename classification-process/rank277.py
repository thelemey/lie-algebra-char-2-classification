"""Note 277. Rank six. Four models over GF(8).
The examples have all seven nonzero weights in GF(8). Run in the classification-process directory.
"""
from drift273 import T,R,X,s,d,drifts,action,generate,basic,I,W,mul,inv,add,combine
from series268 import power
from model124 import combinations,bracket,put
from twist270 import models,tables

def special():
    """Negative table with m=1, U(x)=x^2+x, epsilon=0; compare examples273."""
    mode=1
    E=drifts()[mode]
    H=action(E)
    P={ij:generate(H,mode,*ij) for ij in basic}
    V=[[{} for _ in range(508)]for _ in range(508)]
    def pair(i,j,y):
        V[i][j]=V[j][i]=y
    for i,j in combinations(I,2):
        pair(i,j,T[0][i][j])
    U=[mul[x][x]^x for x in range(8)]
    S=[0]*8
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

def example(name,mixed=False):
    """Models with U=0. In type IV use the high bit for epsilon."""
    T,R,X,e,d=models(name)
    B=tables(name)
    charges={a:(a>>2 if mixed else 0)for a in range(1,8)}
    offsets={a:60+64*(a-1) for a in charges}
    U=[[{}for _ in range(508)]for _ in range(508)]
    def setpair(i,j,v):
        U[i][j]=U[j][i]=v
    for i,j in combinations(I,2):
        setpair(i,j,T[0][i][j])
    for a,t in charges.items():
        o=offsets[a]
        for x in I:
            for i in W:
                setpair(x,o+i,{o+k:mul[power(a,e[x])][u] for k,u in R[t][x][i].items()})
        for i,j in combinations(W,2):
            setpair(o+i,o+j,{k:mul[mul[d[t]][power(a,-e[k])]][u]for k,u in X[t][i][j].items()})
        for b,s in charges.items():
            if b<=a:continue
            for i in W:
                for j in W:
                    y={}
                    for k,p,q,r,u in B[t,s][i][j]:
                        z=offsets[a^b]+k
                        y[z]=y.get(z,0)^mul[mul[power(a,p)][power(b,q)]][mul[power(a^b,r)][u]]
                    setpair(o+i,offsets[b]+j,{k:v for k,v in y.items()if v})
    return U


def diag(T):
 """Check the grading with components of sizes 4,8,...,8."""
 h=[{7:6,8:7},{8:1},{9:1}]
 B={0:[{i:1}for i in range(60)]}
 for a in range(1,8):B[8*a]=[{j:1}for j in range(64*a-4,64*a+60)]
 for a,x in enumerate(h):
    temp={}
    for i,W in B.items():
        p={};q={}
        for w in W:
            y=bracket(T,x,w)
            assert bracket(T,x,y)==y
            put(q,y);add(y,w);put(p,y)
        temp[i]=list(p.values());temp[i+2**a]=list(q.values())
    B=temp
 C=[v for A in B.values()for v in A]
 assert len(C)==508 and len(B)==64
 weights=[i for i in B for v in B[i]]
 assert len(B[0])==4 and all(len(v)==8 for k,v in B.items()if k)
 p={}
 for i,v in enumerate(C):assert put(p,{**v,-1-i:1})
 def red(v):
    while v and max(v)>=0:
        k=max(v);add(v,p[k],v[k])
    return {-1-i:c for i,c in v.items()}
 z=[[red(bracket(T,x,y))for y in C]for x in C]
 assert all(weights[k]==(weights[i]^weights[j]) for i,row in enumerate(z) for j,d in enumerate(row)for k in d)
 return z,weights

def obstruction(T,w):
    """Equations for delta C (nonnegative columns) with Q terms (negative columns)."""
    n=range(508)
    V=[[i for i in n if w[i]==h]for h in range(64)]
    p={}
    Tcommon=[{j for j,v in enumerate(row)if v}for row in T]
    for i,j in combinations(n,2):
        targets=V[w[i]^w[j]]
        b={k:{} for k in targets}
        for l in Tcommon[i].intersection(Tcommon[j]):
            if T[i][l] and T[j][l]:
                for k,c in bracket(T,T[i][l],T[j][l]).items():
                    b[k][-1-l]=c
        for k in targets:
            r={l*512+k:c for l,c in T[i][j].items()}
            for h in V[w[i]]:
                if k in T[h][j]: add(r,{i*512+h:T[h][j][k]})
            for h in V[w[j]]:
                if k in T[i][h]: add(r,{j*512+h:T[i][h][k]})
            r.update(b[k])
            if r:put(p,r)
    rk=sum(h<0 for h in p)
    assert sum(len(l)**2 for l in V)==4048
    print("ranks",len(p)-rk,len(p),flush=True)
    return len(p)-rk,rk


if __name__=='__main__':
    import sys
    for v in sys.argv[1:] or ["I","II"]:
        assert v in {"I","II","III","IV"}
        print("model",v,flush=True)
        M=special() if v=="II" else example("plus" if v=="III" else "minus",v=="IV")
        d0,rk=obstruction(*diag(M))
        print("codimension",rk,flush=True)
        if v in ("I","II"):
            assert d0==4037 and rk=={"I":13, "II":16}[v]
        else:
            assert rk>={"III":18, "IV":20}[v]
