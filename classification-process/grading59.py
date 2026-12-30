"""Note 257. Construct the six graded pieces of S59 and a good torus.
Run from the same directory as squares59.py. No sampling or external packages.
"""
from centres59 import (Rows, bracket, rank, combine, addto, mul, mm,
                       kernel, combinations)
from squares59 import compute
if not __debug__:
    raise RuntimeError("Run without -O")

tab,L=compute()
# Make the quotient representatives deterministic by back substitution.
D=[]
for i in L.pivots:
    u={i:1}
    for j in sorted(L.pivots,reverse=True):
        if j in u:
            addto(u,L.pivots[j],u[j])
    u[i]=1
    D.append(u)
def pre(X,U,Y):
    r=Rows()
    for v in U:r.insert(v)
    def rem(v):
        for j in sorted(r.pivots,reverse=True):
            if j in v:addto(v,r.pivots[j],v[j])
        return v
    q=Rows()
    for y in Y:
        vec=[rem(bracket(tab,x,y)) for x in X]
        for j in set().union(*vec):q.insert({i:w.get(j,0) for i,w in enumerate(vec)})
    return [combine(v,X) for v in kernel(q,range(len(X)))]
def conv(vs):
    r=Rows()
    for v in vs:r.insert(v)
    return list(r.pivots.values())
def br(X,Y):
    return conv(bracket(tab,x,y) for x in X for y in Y)
S=[{i:1} for i in range(59)];D1=pre(S,D,D)
P=conv(D+br(S,D))

assert len(D1)==52 and len(P)==58 and len(pre(S,P,P))==52
assert len(conv(D1+P))==58 and len(conv(D1+pre(S,P,P)))==52
F=[S,P,D1]
while F[-1]:
    V=pre(F[-1],F[-1],P)
    assert len(V)<len(F[-1])
    F.append(V)
print("filtration",list(map(len,F)))
assert list(map(len,F))==[59,58,52,37,21,6,0]
assert len(br(D1,D1))==51 and len(conv(D+br(D1,D1)))==51
for i in range(-2,4):
    for j in range(-2,4):
        target=F[max(0,min(i+j+2,6))]
        assert len(conv(target+br(F[i+2],F[j+2])))==len(target)

def coord(X,Y):
 r=Rows()
 for x in Y:r.insert(x)
 def red(x):
    x=x.copy()
    for i in sorted(r.pivots,reverse=True):
        if i>=0 and i in x:addto(x,r.pivots[i],x[i])
    assert not any(i>=0 for i in x)
    return {-1-i:c for i,c in x.items()}
 B=[]
 for x in X:
    n=len(B);v=x.copy();v[-1-n]=1
    # reduce only nonnegative pivots
    for i in sorted(r.pivots,reverse=True):
        if i in v:addto(v,r.pivots[i],v[i])
    if max(v)>=0:r.insert(v);B.append(x)
 return B,red
G={};fn={}
for i in range(-2,4):G[i],fn[i]=coord(F[i+2],F[i+3])
def m(i,x,j,y):
 if i+j>3 or i+j<-2:return {}
 return fn[i+j](bracket(tab,x,y))
def table():
 T=[(i,x) for i in G for x in G[i]]
 p={d:sum(len(G[e]) for e in G if e<d) for d in G}
 return [[{p[i+j]+a:c for a,c in m(i,x,j,y).items()} for j,y in T] for i,x in T]

def symbols():
    dims=[len(G[i]) for i in G]
    assert dims==[1,6,15,16,15,6]
    print("graded dimensions",dims)
    ranks=[[rank(m(i,x,j,y) for x in G[i] for y in G[j]) for j in G] for i in G]
    print("graded bracket ranks",ranks)
    assert ranks==[[0,0,1,6,14,6],[0,1,6,15,16,15],[1,6,14,16,15,6],
                   [6,15,16,15,6,0],[14,16,15,6,0,0],[6,15,6,0,0,0]]
    for i in range(-1,4):
        assert rank({(k,j):v for k,y in enumerate(G[-1])
                     for j,v in m(i,x,-1,y).items()} for x in G[i])==len(G[i])
    mat=[[[m(0,x,-1,y).get(j,0) for y in G[-1]] for j in range(6)] for x in G[0]]
    piv=Rows()
    def insert(M):
        return piv.insert({(i,j):c for i,row in enumerate(M) for j,c in enumerate(row)})
    basis=[v for v in mat if insert(v)]
    for v in basis:
        for w in mat:
            a=mm(v,w)
            if insert(a):
                basis.append(a)
    assert len(piv)==36
    print("associative algebra on degree -1",len(piv))

def squares(A):
 P=Rows()
 for i,op in enumerate(A):
    r={(p,q):v for p,col in enumerate(op) for q,v in col.items()}
    r[(-1,i)]=1
    assert P.insert(r)
 out=[]
 for op in A:
    r={(p,q):v for p,col in enumerate(op) for q,v in combine(col,op).items()}
    for j in sorted(P.pivots,reverse=True):
        if j in r:addto(r,P.pivots[j],r[j])
    assert all(p<0 for p,q in r)
    out.append({i:c for (p,i),c in r.items()})
 return out
def power(A,p,x):
 r={}
 for i,c in x.items():
    addto(r,p[i],mul[c][c])
    for j,d in x.items():
        if j>i and A[i][j]:addto(r,A[i][j],mul[c][d])
 return r
def bracket0(A,x,y):
 r={}
 for i,c in x.items():
    for j,d in y.items():
        if A[i][j]:addto(r,A[i][j],mul[c][d])
 return r
def test(A,x):
 M=[bracket0(A,x,{i:1}) for i in range(59)]
 B={}
 for l in range(8):
    R=Rows()
    for i in range(59):
        row={j:v.get(i,0) for j,v in enumerate(M)}
        row[i]^=l
        R.insert(row)
    B[l]=list(kernel(R,range(59)))
 print("spectrum",[len(w) for w in B.values()])
 if [len(w) for w in B.values()]!=[3]+7*[8]:return False
 for i in range(1,8):
    vv=B[i]
    inner=[[bracket0(A,u,v) for u in vv] for v in vv]
    for j in range(1,8):
        if i==j:continue
        y=B[j][0]
        h=next(iter(y))
        def evaluate(z):
            return bracket0(A,z,y).get(h,0)
        if rank({l:evaluate(z) for l,z in enumerate(row)} for row in inner)!=8:return False
 return B

def classes():
    # Weight profiles of ordinary central extensions of the graded algebra.
    A=table()
    deg=[i for i in G for x in G[i]]
    pairs=list(combinations(range(59),2))
    n={w:sum(deg[i]+deg[j]==w for i,j in pairs) for w in range(-4,7)}
    rows={w:Rows() for w in n}
    for i,j,k in combinations(range(59),3):
        v={}
        for x,y,z in [(i,j,k),(j,k,i),(k,i,j)]:
            for a,c in A[x][y].items():
                if a!=z:
                    addto(v,{(min(a,z),max(a,z)):c})
        if v:
            rows[deg[i]+deg[j]+deg[k]].insert(v)
    dims={w:n[w]-len(rows[w])-deg.count(w) for w in n}
    print("cohomology by total degree",{w:d for w,d in dims.items() if d})
    assert sum(dims.values())==20
    return rows,deg

def verify_torus():
    A=table()
    p=squares(A)
    x={6:7,51:7,3:5,42:4,9:5,49:5,54:3,57:1,34:1,36:5,52:5,43:5,12:4,45:6,40:2}
    y=power(A,p,x)
    z=power(A,p,y)
    assert power(A,p,z)==x and rank([x,y,z])==3
    images=test(A,x)
    assert images
    print("restricted, 42 nonsingular forms")
    return images

if __name__=="__main__":
    symbols()
    classes()
    verify_torus()
