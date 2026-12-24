"""Exact changes of basis from the repository's catalogue to note 14.

Python 3 + NumPy. Give the path to Lie_char2_checks.zip as first argument.
The optional --search flag regenerates certificates instead of loading them.
"""
import json
from pathlib import Path
import sys
import zipfile
import numpy as np

def mul(a,b):
    v=0
    while b:
        if b&1:v ^= a
        a <<= 1
        if a&16:a ^= 19
        b >>= 1
    return v

M=np.array([[mul(a,b) for b in range(16)] for a in range(16)],dtype=np.uint8)
INV=np.array([0]+[list(M[a]).index(1) for a in range(1,16)],dtype=np.uint8)
SQRT=np.array([list(M.diagonal()).index(a) for a in range(16)],dtype=np.uint8)
X=np.bitwise_xor.reduce
I=np.eye(14,dtype=np.uint8)
V=range(1,8)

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
    free=[j for j in range(14) if j not in p]
    out=I[:,free].copy()
    out[p,:]=r[:len(p),free]
    return out

def det(m):
    return M[m[0,0],m[1,1]]^M[m[1,0],m[0,1]]

def pair(a):
    b=next(j for j in V if j!=a)
    return b,next(j for j in V if j not in (a,b,a^b))

def values(a):
    b,c=pair(a)
    f=np.zeros((8,2),dtype=np.uint8)
    f[[b,b^a,b^c,b^c^a],0]=1
    f[[c,c^a,b^c,b^c^a],1]=1
    return f

def adj(ad,v):
    return X(M[v[:,None,None],ad],axis=0)

def search(ad,seed):
    rng=np.random.default_rng(seed)
    gens=np.array(list(ad)+[mm(a,a) for a in ad])
    for trial in range(30000):
        s=adj(gens,rng.integers(16,size=len(gens)))
        start=s.copy()
        for _ in range(4):s=mm(s,s)
        if not np.array_equal(start,s):continue
        U={j:null(s^M[j,I]) for j in range(1,16)}
        U={j:u for j,u in U.items() if u.shape[1]}
        if len(U)!=7 or any(m.shape[1]!=2 for m in U.values()):continue
        x,y=sorted(U)[:2]
        z=next(j for j in U if j not in (x,y,x^y))
        roots=[0,x,y,x^y,z,x^z,y^z,x^y^z]
        if set(roots[1:])!=set(U):continue
        B=[]
        for a in V:
            W=U[roots[a]]
            E=np.zeros((2,2),dtype=np.uint8)
            for i,b in enumerate(pair(a)):
                v=U[roots[b]][:,0:1]
                pos=np.flatnonzero(v)[0]
                for j in range(2):
                    q=adj(ad,W[:,j])
                    r=mm(q,mm(q,v))
                    E[i,j]=SQRT[M[r[pos,0],INV[v[pos,0]]]]
            if not det(E):break
            B.append(mm(W,inverse(E)))
        if len(B)==7:
            return np.hstack(B)
    raise RuntimeError("no split torus found")

def verify(ad,B):
    # B maps the functional coordinate basis to the catalogue basis.
    T=inverse(B)
    table=[mm(T,mm(adj(ad,v),B)) for v in B.T]
    A=[0,1]
    for b in range(2,8):
        a=b^1
        k=next(i for i in (0,1) if values(a)[1,i])
        A.append(int(det(table[2*a-2+k][2*b-2:2*b,:2])))
    rho=A[1]^A[2]^A[3]
    assert all(A[1:])
    L=[0]+[rho^a for a in A[1:]]
    assert all(L[i]^L[j]==L[i^j] for i in V for j in V)
    for i in range(14):
        a=i//2+1
        x=values(a)[:,i%2]
        for j in range(14):
            b=j//2+1
            y=values(b)[:,j%2]
            expected=np.zeros(14,dtype=np.uint8)
            if a!=b:
                d=a^b
                for pos,c in enumerate(pair(d)):
                    s=M[M[L[c],A[c]],M[INV[A[a]],INV[A[b]]]] if x[b] and y[a] else 0
                    if x[c] and y[a]:s ^= M[A[d],INV[A[a]]]
                    if y[c] and x[b]:s ^= M[A[d],INV[A[b]]]
                    expected[2*d-2+pos]=s
            assert np.array_equal(expected,table[i][:,j]),(i,j,expected,table[i][:,j])
    name="I" if not any(L) else ("II" if not rho else "III")
    return dict(type=name,rho=rho,L=[L[1],L[2],L[4]],A=A[1:],basis=B.tolist())

if __name__=="__main__":
    path=Path(__file__).with_name("catalogue14.json")
    archive=zipfile.ZipFile(sys.argv[1])
    regen="--search" in sys.argv
    data={} if regen else json.loads(path.read_text())
    for i in ("9","10","11"):
        raw=json.loads(archive.read("results/"+i+".json"))["ad"]
        ad=np.array([[[(v>>j)&1 for v in row] for j in range(14)] for row in raw],dtype=np.uint8)
        B=search(ad,100+int(i)) if regen else np.array(data[i]["basis"],dtype=np.uint8)
        result=verify(ad,B)
        if not regen:assert result==data[i]
        data[i]=result
        print("M"+i.zfill(2),{k:v for k,v in result.items() if k!="basis"},"196 brackets OK")
    if regen:
        path.write_text(json.dumps(data,indent=1)+"\n")
