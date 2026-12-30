"""Separating invariant in dimension 252. Run on the five exported tables.
The last two (mixed) inputs represent one ordinary class by the bridge in 275.
"""
from pathlib import Path
from model124 import bracket,combine,add,put,mul,combinations,rank
def get(path):
    R=range(252)
    T=[[{}for _ in R]for _ in R]
    for row in Path(path).read_text().splitlines():
        i,j,*v=map(int,row.split())
        T[i][j]=T[j][i]=dict(zip(v[::2],v[1::2]))
    return T
def diag(T):
 n=range(252)
 h=[{7:6,8:7},{8:1},{9:1}]
 B={0:[{i:1}for i in range(60)],8:[{i:1}for i in range(60,124)],16:[{i:1}for i in range(124,188)],24:[{i:1}for i in range(188,252)]}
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
    n=range(252)
    V=[[i for i in n if w[i]==h]for h in range(32)]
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
            r={l*256+k:c for l,c in T[i][j].items()}
            for h in V[w[i]]:
                if k in T[h][j]: add(r,{i*256+h:T[h][j][k]})
            for h in V[w[j]]:
                if k in T[i][h]: add(r,{j*256+h:T[i][h][k]})
            r.update(b[k])
            if r:put(p,r)
    rk=sum(h<0 for h in p)
    assert sum(len(l)**2 for l in V)==2000
    assert len(p)-rk==1990
    return rk

if __name__=="__main__":
    for path,expected in [('series268_minus_252.txt',13),
                          ('example273_1_0.txt',16),
                          ('series268_plus_252.txt',18),
                          ('twist270_minus_252.txt',20),
                          ('twist270_plus_252.txt',20)]:
        T=get(path)
        v=obstruction(*diag(T))
        print(path,'codimension',v)
        assert v==expected
