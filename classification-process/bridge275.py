"""An explicit algebra containing both A and B with zero z-coordinate, Note 275.
Regenerate the brackets from Note 273, then verify the finite table directly.
"""
from drift273 import T,R,X,d,action,generate,basic,drifts,W,I,inv,push,mul
from auto272 import coords
from model124 import combine, add, bracket, export, combinations, rank
from negative124 import verify
from functools import lru_cache

@lru_cache(None)
def const(L):
    # Constant term of sum h*t^u*(1+t)^v, regular at zero.
    low=min(v for u,v,h in L)
    poly={}
    for u,v,h in L:
        for i in range(v-low+1):
            if (i & (v-low))==i:
                poly[u+i]=poly.get(u+i,0)^h
    assert all(not c or x>=0 for x,c in poly.items())
    return poly.get(0,0)

def construct():
    E=drifts()[0]
    H=action(E)
    P={ij:generate(H,0,*ij) for ij in basic}
    L=[[{} for _ in range(252)]for _ in range(252)]
    def pair(i,j,y):
        assert i!=j and not L[i][j]
        L[i][j]=L[j][i]=y
    # F, V, W, Z. The basis of Z represents [v,W] for v=V_27.
    V,A,Z=60,124,188
    v=V+27
    g=[{i:1}for i in I]
    for i in I:add(g[i],E[i])
    for i,j in combinations(I,2):pair(i,j,T[1][i][j])
    for x in I:
        for i in W:
            pair(x,V+i,{V+y:c for y,c in R[1][x][i].items()})
            w=combine(g[x],[row[i]for row in R[0]])
            pair(x,A+i,{A+y:c for y,c in w.items()})
    for i,j in combinations(W,2):
        pair(V+i,V+j,{k:mul[d[1]][c]for k,c in X[1][i][j].items()})
        w=combine(X[0][i][j],g)
        pair(A+i,A+j,{k:mul[d[0]][c]for k,c in w.items()})
    # Two double products give the other data.
    for y in W:
        for u in W:
            for i,offset,out in [(0,A,V),(1,V,A)]:
                w={}
                for l,p,q,r,h,t in P[1,0][27][y]:
                    for k,p1,q1,r1,h1,t1 in P[i,1][u][l]:
                        push(w,out+k,(r+q1,q+(p1 if i==0 else r1),mul[t][t1]))
                pair(offset+u,Z+y,{k:c for k,L0 in w.items()if (c:=const(tuple(L0)))})
    # Invert ad(v) from Z to W.
    piv={}
    for y in W:
        from model124 import put
        assert put(piv,{**L[v][Z+y],-1-y:1})
    assert min(piv)>=A
    def backward(r):
        r=r.copy()
        while r and max(r)>=0:
            k=max(r)
            add(r,piv[k],r[k])
        return {Z-1-j:t for j,t in r.items()}
    for u in W:
        for y in W:
            r=combine(L[v][V+u],L[A+y])
            add(r,L[V+u][Z+y])
            pair(V+u,A+y,backward(r))
    for j in W:assert L[v][A+j]=={Z+j:1}
    for x in I:
        for j in W:
            r=combine(L[x][v],L[A+j])
            add(r,combine(L[x][A+j],L[v]))
            pair(x,Z+j,r)
    for i,j in combinations(W,2):
        r=combine(L[A+i][Z+j],L[v])
        add(r,combine(L[v][Z+j],L[A+i]))
        pair(Z+i,Z+j,r)
    return L

def check(L):
    n=range(252)
    for i in n:
        assert not L[i][i]
        for j in range(i):
            assert L[i][j]==L[j][i]
    count=0
    for i,j,k in combinations(n,3):
        v=combine(L[i][j],L[k])
        add(v,combine(L[j][k],L[i]))
        add(v,combine(L[k][i],L[j]))
        assert not v,(i,j,k,v)
        count+=1
    assert count==2635500
    print("Jacobi",count)
    for i,o,p in [(1,60,124),(0,124,60)]:
        sq=verify(T[i])
        emb=[{j:1}for j in I]
        if i==0:
            for j in I:add(emb[j],drifts()[0][j])
        u=next(t for t in range(1,8)if mul[t][t]==inv[d[i]])
        emb.extend([{o+j:u}for j in W])
        assert rank(emb)==124
        Y=set(range(p,p+64))|set(range(188,252))
        S=set(n)-Y
        assert all(set(L[y][z])<=S for y,z in combinations(Y,2))
        assert rank(L[y][z]for y,z in combinations(Y,2))==124
        f=coords(i)[0]
        for j,x in enumerate(emb):
            for k in range(j):
                assert bracket(L,x,emb[k])==combine(T[i][j][k],emb)
            q=combine(sq[j],emb)
            for y in Y:
                a=combine(x,L[y])
                assert set(a)<=Y
                r=bracket(L,x,a)
                add(r,combine(q,L[y]))
                assert r==({y:mul[f[j]][f[j]]} if j in f else {})
        print("embedding",i,"character ell_0, brackets OK")
if __name__=="__main__":
    L=construct()
    check(L)
    export(L,'bridge275.txt')
