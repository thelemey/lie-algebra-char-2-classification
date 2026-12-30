"""Upper bounds for mixed tensor products for all b/c outside {0,1}.
Run python3 -B hom270.py. Uses only F8-polynomials, encoded in 3-bit blocks.
"""
from functools import lru_cache
from twist270 import models,W,mul,cyclic,add
@lru_cache(None)
def pmul(a,b):
 v=0
 while b:
    if b&7:
        x=a;y=0;z=0
        while x:
            y|=mul[b&7][x&7]<<z
            z+=3;x>>=3
        v^=y
    b>>=3;a<<=3
 return v
@lru_cache(None)
def unit(p):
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
 for x in range(1,59):
    if set(M[x][0])-{0}:continue
    c=M[x][0].get(0,0)
    assert not c or e[x]==0
    equations(lin(N[x],1<<(3*max(0,e[x]))),
              transpose(lin(O[x],1<<(3*max(0,-e[x])))),c)
    if len(p)>=4096:break
 if r[0]=='plus' and r[1]==1 and len(p)<4096:
    # First charge normalized to 1, second and third t/(1+t),1/(1+t).
    # Multiply by t to clear denominators for these three stabilizers.
    for x,y,z in [(4,16,6),(5,15,6),(6,12,3)]:
        assert e[x]==-1 and e[y]==0
        row=M[x][0].copy()
        add(row,M[y][0],z)
        assert not row
        equations(lin(N[x],9,N[y],z<<3),
                  transpose(lin(O[x],9<<3,O[y],z<<3)),0)
 print(r,4096-len(p),'skipped',bad,'max bits',mx)
 return 4096-len(p)

if __name__=="__main__":
 for name in ['minus','plus']:
    T,R,X,e,d=models(name)
    for M in R:cyclic(M)
    for i,j,k in [(1,0,0),(1,1,0),(0,0,0),(0,0,1),(0,1,1),(1,0,1),(1,1,1)]:
        u=hom((name,i,j,k),R[i],R[j],R[k],e)
        assert u==int(i^j==k)
