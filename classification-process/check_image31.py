"""Note 97. Exact elimination over F8 = F2[t]/(t^3+t+1).
Weights 1..7 have two consecutive basis vectors in 0..13.
The binary torus has indices 14..16, lifts have indices 17..30.
In C coefficients use -1 for constants, 0..2 for linear parameters,
and tuples for unknown brackets and squares. Diagonal lift entries
are used only for the restricted identity, not for alternation.
"""
from itertools import product,combinations
def mul(x,y):
    z=0
    while y:
        if y&1:z^=x
        x=(x<<1)^(11 if x&4 else 0)
        y>>=1
    return z
T=[[mul(i,j) for j in range(8)] for i in range(8)]
def m(*xs):
    v=1
    for x in xs:v=T[v][x]
    return v
def inv(x):return T[x].index(1)
def add(a,i,x):
    if x:
        a[i]=a.get(i,0)^x
        if not a[i]:del a[i]
def inc(a,b,c=1):
    for i,x in b.items():add(a,i,T[x][c])
def bits(a):return [i for i in (1,2,4) if i&a]
class System:
    def __init__(self):
        self.keys={}
        self.rows={}
    def var(self,k):return self.keys.setdefault(k,len(self.keys))
    def row(self,b):
        while b:
            j=max(b)
            if j in self.rows:inc(b,self.rows[j],b[j])
            else:
                c=inv(b[j])
                self.rows[j]={i:T[c][x] for i,x in b.items()}
                return
    def proj(self,dim=3):
        return [s for s in range(dim) if s not in self.rows]
    def sol(self,p):
        s={p:1}
        for j,r in sorted(self.rows.items()):
            for i,c in r.items():
                if i!=j and i in s:add(s,j,T[c][s[i]])
        return {k:s[j] for k,j in self.keys.items() if j in s}
V=range(1,8)
D=range(14)
H=range(14,17)
wt=[a for a in V for _ in range(2)]+[0]*3
def basis(i):return (2*i-2,2*i-1) if i else H
def model(rho,L):
    A={}
    u=[]
    bc={}
    for i in V:
        A[i]=rho
        for z in bits(i):A[i]^=L[z>>1]
        b=next(j for j in V if j!=i)
        c=next(j for j in V if j not in (i,b,i^b))
        bc[i]=(b,c)
        u.extend([{0:0,i:0,b:s,b^i:s,c:t,c^i:t,b^c:s^t,b^c^i:s^t} for s,t in ((1,0),(0,1))])
    br={}
    for x,y in product(range(17),repeat=2):
        i,j=wt[x],wt[y]
        z=br[x,y]={}
        if i==j:continue
        if not i or not j:
            if (i|j)&(1<<(max(x,y)-14)):z[min(x,y)]=1
            continue
        p,v=u[x][j],u[y][i]
        for c,h in zip(bc[i^j],basis(i^j)):
            zc=(m(A[c]^rho,A[c],p,v,inv(A[i]),inv(A[j]))^m(A[i^j],inv(A[i]),u[x][c],v)^m(A[i^j],inv(A[j]),u[y][c],p))
            add(z,h,zc)
    return br,A,u

def test(rho,L):
    br,A,u=model(rho,L)
    S=System()
    B={(i,j):S.var((i,j)) for i,j in combinations([1,2,4],2)}
    F={}
    for x,y in product(D,D):
        i,j=wt[x],wt[y]
        f=F[x,y]={}
        if i!=j:
            for t in basis(i^j):f[t]={S.var(('f',x,y,t)):1}
        elif x!=y:
            for h in H:
                c=1<<(h-14)
                f[h]={B[min(c,z),max(c,z)]:inv(A[i]) for z in bits(i) if z!=c}
    def eq(x,y,z,square=False):
        a={r:{} for r in basis(wt[x]^wt[y]^wt[z])}
        def step(x,y,z):
            for t,c in br[y,z].items():
                for r,b in F[x,t].items():inc(a[r],b,c)
            for t,b in F[y,z].items():
                for r,c in br[x,t].items():inc(a[r],b,c)
        step(x,y,z)
        if not square:
            step(y,x,z)
            for t,c in br[x,y].items():
                for r,b in F[t,z].items():inc(a[r],b,c)
        for b in a.values():S.row(b)
    for x,y in combinations(D,2):
        for z in D:eq(x,y,z)
    assert (len(S.keys),len(S.rows))==(339,309)
    for x,z in product(D,repeat=2):eq(x,x,z,True)
    assert len(S.rows)==309
    return S,F,br,A,u
models=[(1,(0,0,0)),(0,(1,2,4)),(1,(2,0,0))]

from itertools import combinations_with_replacement as cw
Lifts=range(17,31)
def quadratic(data):
    S,F,br,A,u=test(*data)
    rows=System()
    for x,y in product(D,repeat=2):
        if wt[x]==wt[y]:continue
        for t in F[x,y]:
            v={}
            for p,c in br[x,y].items():add(v,(p,t),c)
            for p in basis(wt[y]):add(v,(y,p),br[x,p].get(t,0))
            row={rows.var(k):c for k,c in v.items()}
            n=len(rows.rows)
            rows.row(row)
            if len(rows.rows)>n:S.row(dict(F[x,y][t]))
    free=S.proj(len(S.keys))
    assert len(rows.rows)==27 and len(free)==3
    lin=[S.sol(i) for i in free]
    P=range(len(free))
    U=System()
    Q={k:U.var(k) for k in cw(P,2)}
    C={};o=-1
    def addc(x,y,t,k,c):
        if c:
            add(C[x,y].setdefault(t,{}),k,c)
    for x,y in product(range(31),repeat=2):C[x,y]={}
    for x,y in product(range(17),repeat=2):
        for t,c in br[x,y].items():addc(x,y,t,o,c)
    for x in range(17):
        for y in D:
            for t,c in br[x,y].items():addc(x,17+y,t+17,o,c)
            if x in D:
                for t,r in F[x,y].items():
                    for p in P:
                        for k,c in r.items():
                            addc(x,17+y,t,p,T[c][lin[p].get(list(S.keys)[k],0)])
            C[y+17,x]=C[x,y+17]
    for x,y in combinations(D,2):
        i=wt[x]^wt[y]
        for t in basis(i):
            addc(x+17,y+17,t,('g',x,y,t),1)
            if i:
                for a,b in ((x,y),(y,x)):
                    for p,c in C[a,b+17].get(t,{}).items():addc(x+17,y+17,t+17,p,c)
        C[y+17,x+17]=C[x+17,y+17]
    for x in D:
        for t in H:addc(x+17,x+17,t,('sq',x,t),1)
    def eq(x,y,z):
        a={}
        for i,j,k in ((x,y,z),(y,z,x),(z,x,y)) if y!=z else ((x,y,z),(y,z,x)):
            for t,r in C[j,k].items():
                for w,b in C[i,t].items():
                    for h,c in r.items():
                        for l,d in b.items():
                            if l==o or h==o:
                                e=h if l==o else l
                                if e==o:idx=-1
                                elif isinstance(e,int):idx=-2-e
                                else:idx=U.var(e)
                            else:idx=Q[min(h,l),max(h,l)]
                            add(a.setdefault(w,{}),idx,T[c][d])
        for r in a.values():
            assert all(i>=0 for i in r),r
            U.row(r)
    for x in D:
        for y,z in cw(Lifts,2):eq(x,y,z)
    assert len(U.keys)==len(U.rows)==237
    print(data,"first system rank 309, gauge 27, second system rank 237/237")
    return S,U,C,lin

if __name__=="__main__":
    for data in models:
        quadratic(data)
