"""Automorphisms in Note 272. Polynomial matrices in one variable u over GF(8)."""
from twist270 import models, I, W, mul, inv, combine, add
from model124 import rank, bracket
from orbit262 import correction
from functools import reduce
from operator import xor
def dot(x,y):return reduce(xor,(mul[t][y.get(i,0)]for i,t in x.items()),0)
def coords(i):
    return [[{0:1,122:6},{2:1,119:7},{3:1,109:3},{4:1,121:3},{59:1,120:6}],
            [{0:1},{2:1,83:6},{3:1,87:6,115:3},{4:1,109:6},{59:1}]][i]
def kir(T,f):
    return rank({j:c for j,x in enumerate(row)if (c:=dot(x,f))}for row in T)
def inc(y,i,k,t):
    v=y.get((i,k),0)^t
    if v:y[i,k]=v
    else:y.pop((i,k),None)
def pbr(T,x,y):
    r={}
    for (i,p),t in x.items():
        for (j,q),u in y.items():
            for k,c in T[i][j].items():
                inc(r,k,p+q,mul[mul[t][u]][c])
    return r
def lift(T,h):
    G=[]
    for j in I:
        x={(j,0):1}
        for k,c in T[h][j].items():inc(x,k,1,c)
        for k,c in correction[h].get(j,{}).items():inc(x,k,2,c)
        G.append(x)
    G+=[{(60,0):1}]+[{}for _ in range(63)]
    for k,c in T[h][60].items():inc(G[60],k,1,c)
    seen=[60]
    for i in seen:
        for j in range(1,22):
            y=T[i][j]
            missing=[v for v in y if v not in seen]
            if len(missing)!=1:continue
            k=missing[0]
            m=pbr(T,G[i],G[j])
            for v,c in y.items():
                if v!=k:add(m,G[v],c)
            add(G[k],m,inv[y[k]])
            seen.append(k)
    assert len(seen)==64
    return G
def check(T,h,L):
    G=lift(T,h)
    for i,row in enumerate(T):
        for j in range(i):
            assert combine(row[j],G)==pbr(T,G[i],G[j]),(h,i,j)
    for i,g in enumerate(G):
        w={}
        for (j,r),c in g.items():
            for (k,t),b in G[j].items():
                inc(w,k,r+t,mul[b][c])
        assert w=={(i,0):1}
    change=[]
    for x,f in enumerate(L):
        g={}
        for i,col in enumerate(G):
            for (k,t),c in col.items():
                if k in f and t:inc(g,i,t,mul[c][f[k]])
        if g:
            for j,r in enumerate(L):
                for m in range(1,5):
                    a=g.get((next(iter(r)),m))
                    if a:
                        change.append((x,j,m,a))
                        for y,c in r.items():inc(g,y,m,mul[c][a])
            assert not g,(h,g)
    print(h,change,max(r for col in G for k,r in col))
    return change
if __name__=="__main__":
    for i,T in enumerate(models('minus')[0]):
        L=coords(i)
        print(i,[kir(T,l)for l in L],kir(T,{**L[3],**L[4]}),kir(T,{**L[0],**L[4]}))
        for h in (11,12,15,17,18,20,32):check(T,h,L)

def pencil(T,L):
    # Rank for l_0 + t*l_59 over the polynomial ring, constant pivots.
    from up272 import pmul
    A=[{j:c for j,x in enumerate(row)
        if (c:=dot(x,L[0])^(dot(x,L[4])<<3))} for row in T]
    n=0
    while any(A):
        i,j=next((i,j)for i,row in enumerate(A)for j,c in row.items()if 0<c<8)
        row=A.pop(i)
        u=inv[row[j]]
        for x in A:
            if j not in x:continue
            v=pmul(x[j],u)
            for k,c in row.items():
                a=x.get(k,0)^pmul(v,c)
                if a:x[k]=a
                else:x.pop(k,None)
        n+=1
    return n

if __name__=="__main__":
    for i,T in enumerate(models('minus')[0]):
        L=coords(i)
        print("rank of pencil",pencil(T,L))
