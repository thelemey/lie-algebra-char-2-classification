"""Upper bounds for mixed tensor products for all b/c outside {0,1}.
Run python3 -B up272.py. Monomial t^i w^j is in block i+64*j of 3 bits.
"""
from functools import lru_cache
from twist270 import models,W,mul,cyclic,add
from ordinary262 import D
from negative124 import F
def drifts():
 return [F[26],[{k:c for k,c in D.get(i,{}).items()if k<59}for i in range(60)]]

stride=64
@lru_cache(None)
def pmul(a,b):
    v=0
    while b:
        j=((b&-b).bit_length()-1)//3
        c=(b>>(3*j))&7
        b^=c<<(3*j)
        x=a
        while x:
            k=((x&-x).bit_length()-1)//3
            assert k%stride+j%stride<stride
            d=(x>>(3*k))&7
            x^=d<<(3*k)
            v^=mul[c][d]<<(3*(j+k))
    return v
@lru_cache(None)
def unit(p):
    if p.bit_length()>3*stride:return False
    while not p&7:p>>=3
    while p>7:
        q=0;r=p
        while r:r>>=3;q^=r
        if ((q<<3)^q)!=p:return False
        p=q
    return True
def hom(r,M,N,O,e):
 p={};bad=0;mx=0
 def putrow(a):
    nonlocal bad,mx
    while a:
        j=max(a)
        if j not in p:
            if not unit(a[j]):
                bad+=1
                return
            p[j]=a
            mx=max(mx,max(a.values()).bit_length())
            return
        c=a[j];d=p[j][j]
        if d!=1:a={u:pmul(k,d)for u,k in a.items()}
        for u,k in p[j].items():
            v=a.get(u,0)^pmul(k,c)
            if v:a[u]=v
            else:a.pop(u,None)
        if a:
            z=min(((v&-v).bit_length()-1)//3 for v in a.values())
            if any(v.bit_length()>3*stride for v in a.values()):z=0
            if z:a={i:v>>(z*3)for i,v in a.items()}
 # A linear system obtained by fixing a cyclic vector in the first module.
 # Index 64*i+j represents the coefficient of output j at input i.
 def equations(C,D,scalar):
    for i in W:
        for j in W:
            a={k*64+j:t for k,t in C[i].items()}
            b=i*64+j
            if scalar:a[b]=a.get(b,0)^scalar
            for k,v in D[j].items():
                b=i*64+k
                a[b]=a.get(b,0)^v
            if a:putrow({k:v for k,v in a.items()if v})
 def transpose(A):
    return [{i:v for i,row in enumerate(A) if (v:=row.get(j))}for j in W]
 def lin(A,u,B=None,v=0):
    out=[]
    for i in W:
        h={j:pmul(k,u) for j,k in A[i].items()}
        if v:
            for j,k in B[i].items():
                h[j]=h.get(j,0)^pmul(v,k)
        out.append({j:k for j,k in h.items()if k})
    return out
 E=drifts()[r[0]]
 def mat(M,x,p,shift):
    U=lin(M[x],1<<(3*p))
    for k,m in E[x].items():
        assert e[k]==e[x]-1
        for i,col in enumerate(M[k]):
            for j,u in col.items():
                U[i][j]=U[i].get(j,0)^(mul[u][m]<<(3*(stride+p-shift)))
    return U
 for x in sorted(range(7,59),key=lambda j:bool(E[j])):
    if set(M[x][0])-{0}:continue
    c=M[x][0].get(0,0)
    assert not c or e[x]==0
    h=max(0,(2 if E[x] else 0)-e[x])
    equations(mat(N,x,h+e[x],2),transpose(mat(O,x,h,0)),c<<(3*h))
    if len(p)>=4096:break
 print(r,4096-len(p),'skipped',bad,'max bits',mx)
 return 4096-len(p)

if __name__=="__main__":
 for name in [0,1]:
    T,R,X,e,d=models("minus")
    for M in R:cyclic(M)
    for i,j,k in [(1,0,0),(1,1,0),(0,0,0),(0,0,1),(0,1,1),(1,0,1),(1,1,1)]:
        u=hom((name,i,j,k),R[i],R[j],R[k],e)
        assert u==int((i^j)==k)

