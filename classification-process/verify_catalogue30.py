"""Verify note 18 against four dimension-30 tables from Lie_char2_checks.zip."""
import sys
import json
import zipfile
import numpy as np
from random import Random
from itertools import combinations
from pathlib import Path

def mul(a,b):
    v=0
    while b:
        if b&1:v ^= a
        a <<= 1
        if a&256:a ^= 0x11d
        b >>= 1
    return v

M=np.array([[mul(a,b) for b in range(256)] for a in range(256)],dtype=np.uint8)
INV=np.array([0]+[list(M[a]).index(1) for a in range(1,256)],dtype=np.uint8)
SQRT=np.array([list(M.diagonal()).index(a) for a in range(256)],dtype=np.uint8)
AS={v^int(M[v,v]):v for v in reversed(range(256))}
X=np.bitwise_xor.reduce
I=np.eye(30,dtype=np.uint8)
V=range(1,16)
base=[1,2,4,8]

def mm(a,b):
    return X(M[a[:,:,None],b[None,:,:]],axis=1)

def reduce(mat,augment=None):
    rows,cols=mat.shape
    a=mat.copy() if augment is None else np.hstack((mat,augment))
    piv=[]
    for j in range(cols):
        i=len(piv)
        h=next((k for k in range(i,rows) if a[k,j]),None)
        if h is None:continue
        a[[i,h]]=a[[h,i]]
        a[i]=M[INV[a[i,j]],a[i]]
        s=a[:,j].copy()
        s[i]=0
        a ^= M[s[:,None],a[i,None,:]]
        piv.append(j)
    return a,piv

def inverse(a):
    rows,p=reduce(a,np.eye(len(a),dtype=np.uint8))
    assert len(p)==len(a)
    return rows[:,len(a):]

def null(a):
    r,p=reduce(a)
    free=[j for j in range(30) if j not in p]
    out=I[:,free].copy()
    out[p,:]=r[:len(p),free]
    return out

def det(m):
    return M[m[0,0],m[1,1]]^M[m[1,0],m[0,1]]

def pair(a):
    b=next(j for j in V if j!=a)
    return b,next(j for j in V if j not in (a,b,a^b))

def adj(ad,v):
    return X(M[v[:,None,None],ad],axis=0)

def split(ad,rng):
    roots=[0]
    for j in range(1,256):
        y=j
        for _ in range(4):y=M[y,y]
        if y==j and j not in roots:
            roots += [j^k for k in roots]
    assert len(roots)==16
    gens=np.array(list(ad)+[mm(a,a) for a in ad])
    for _ in range(1000):
        s=X(gens[[rng.randrange(len(gens)) for j in range(20)]],axis=0)
        start=s.copy()
        for _ in range(4):s=(s@s)&1
        if not np.array_equal(start,s) or null(s).shape[1]:continue
        U={j:null(s^M[roots[j],I]) for j in V}
        if all(m.shape[1]==2 for m in U.values()):
            return U
    raise RuntimeError("no initial split")

def scalar(R,Y):
    v=Y[:,0:1]
    i=np.flatnonzero(v)[0]
    return int(M[mm(R,v)[i,0],INV[v[i,0]]])

def projections(ad,U):
    P={}
    for a in V:
        P[a]=np.zeros((16,2),dtype=np.uint8)
        for k in (0,1):
            t=adj(ad,U[a][:,k])
            R=mm(t,t)
            for b in base:
                val=SQRT[scalar(R,U[b])]
                for i in V:
                    if i&b:P[a][i,k]^=val
    return P

def search(ad,seed):
    rng=Random(seed)
    U=split(ad,rng)
    for step in range(3000):
        if step%5==0:
            P=projections(ad,U)
            if all(det(P[a][[b,c]]) for a in V for b,c in combinations(V,2) if a not in (b,c,b^c)):
                return np.hstack([mm(U[a],inverse(P[a][list(pair(a))])) for a in V])
        d=rng.choice(V)
        for _ in range(100):
            v=mm(U[d],np.array([[rng.randrange(256)],[rng.randrange(256)]],dtype=np.uint8))
            t=adj(ad,v[:,0])
            R=mm(t,t)
            z=[0]*16
            for b in base:
                r=scalar(R,U[b])
                if r not in AS:break
                for a in V:
                    if a&b:z[a]^=AS[r]
            else:
                if not z[d]:
                    U={a:M[1^z[a],w]^mm(t,w) for a,w in U.items()}
                    break
    raise RuntimeError("no regular configuration")

def wedge(r,s):
    H=M[r[:,None],s[None,:]]
    return H^H.T

def verify(ad,B):
    U={j:B[:,2*j-2:2*j] for j in V}
    P=projections(ad,U)
    assert all(np.array_equal(P[a][list(pair(a))],np.eye(2,dtype=np.uint8)) for a in V)
    T=inverse(B)
    table=[mm(T,mm(adj(ad,v),B)) for v in B.T]
    A=[0,1]
    for b in range(2,16):
        a=b^1
        k=next(i for i in (0,1) if P[a][1,i])
        A.append(int(M[det(table[2*a-2+k][2*b-2:2*b,:2]),INV[M[P[a][1,k],P[a][1,k]]]]))
    assert all(A[1:])
    F={a:M[A[a],wedge(P[a][:,0],P[a][:,1])] for a in V}
    for a in V:
        for i,j in combinations(V,2):
            assert bool(F[a][i,j]) == (a not in (i,j,i^j))
    tau=np.zeros((16,16,16),dtype=np.uint8)
    for a,b,c in combinations(base,3):
        value=F[a][b,c]^F[b][a,c]^F[a^b][a,c]
        bits=np.array([[int(bool(i&h)) for h in (a,b,c)] for i in range(16)])
        for i,j in combinations(range(16),2):
            mask=(bits@np.cross(bits[i],bits[j]))&1
            tau[i,j]^=value*mask.astype(np.uint8)
            tau[j,i]=tau[i,j]
    for a,b in combinations(V,2):
        assert np.array_equal(tau[a,b],F[a][b]^F[b][a]^F[a^b][a])
    def product(a,b,x,y,G):
        u=a^b
        z=np.zeros(16,dtype=np.uint8)
        p,v=x[b],y[a]
        z[a]=z[b]=M[p,v]
        for c in G:
            if c in (a,b,u):continue
            R=tau[a,b,c]
            s,t,w=G[a][b,c],G[b][a,c],G[c][a,b]
            D=s^t^R
            z[c]=(M[M[M[w,w^R],z[a]],M[INV[s],INV[t]]]
                  ^M[M[D,INV[s]],M[x[c],v]]^M[M[D,INV[t]],M[p,y[c]]])
        return z
    # Reconstruct F from the four initial forms and tau alone.
    G={i:F[i] for i in base}
    for u in sorted(V,key=int.bit_count):
        if u in base:continue
        a=u&-u
        b=u^a
        r=tau[a,b]^G[a][b]^G[b][a]
        def norm(i,j):
            h=next(k for k in base if G[i][k,j])
            return M[INV[G[i][h,j]],G[i][h]]
        z=product(a,b,norm(a,b),norm(b,a),G)
        for j in V:
            z[j]=X(z[[k for k in base if k&j]])
        G[u]=wedge(r,z)
        assert np.array_equal(G[u],F[u])
    for i in range(30):
        a=i//2+1
        for j in range(30):
            b=j//2+1
            expected=np.zeros(30,dtype=np.uint8)
            if a!=b:
                u=a^b
                z=product(a,b,P[a][:,i%2],P[b][:,j%2],G)
                coeff=z[list(pair(u))]
                assert np.array_equal(mm(P[u],coeff[:,None])[:,0],z)
                expected[2*u-2:2*u]=coeff
            assert np.array_equal(expected,table[i][:,j])
    types={}
    for i,j,k in combinations(V,3):
        if i^j==k:continue
        S=tuple(sorted([i,j,k,i^j,i^k,j^k,i^j^k]))
        tag="II" if not tau[i,j,k] else ("I" if F[i][j,k]==F[j][i,k]==F[k][i,j]==tau[i,j,k] else "III")
        if S in types:assert types[S]==tag
        types[S]=tag
    assert len(types)==15
    return dict(sections={s:list(types.values()).count(s) for s in ("I","II","III")},tau=[int(tau[i,j,k]) for i,j,k in combinations(base,3)],
                forms={str(i):[int(F[i][j,k]) for j,k in combinations(base,2)] for i in base},
                basis=B.tolist())

if __name__=="__main__":
    path=Path(__file__).with_name("catalogue30.json")
    archive=zipfile.ZipFile(sys.argv[1])
    regen="--search" in sys.argv
    data={} if regen else json.loads(path.read_text())
    for i in ("35","36","37","39"):
        raw=json.loads(archive.read("results/"+i+".json"))["ad"]
        ad=np.array([[[(v>>j)&1 for v in row] for j in range(30)] for row in raw],dtype=np.uint8)
        B=search(ad,100+int(i)) if regen else np.array(data[i]["basis"],dtype=np.uint8)
        result=verify(ad,B)
        if not regen:assert result==data[i]
        data[i]=result
        print("M"+i,result["tau"],result["sections"],"15 forms, 900 brackets OK")
    if regen:
        path.write_text(json.dumps(data,indent=1)+"\n")
