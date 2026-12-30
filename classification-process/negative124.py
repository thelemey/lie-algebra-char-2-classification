"""Note 263. Two 64-dimensional modules on the b=0 axis.
Python 3 without -O. Needs only model124.py and graded59_257.txt.
Use --export to regenerate both text tables.
"""
from functools import lru_cache, reduce
from operator import xor
from model124 import (I, std, mul, inv, add, combine, bracket, rank, put,
                     build, read_even, torus, export, combinations, sys)

def negative():
    f=read_even()
    a0={(0,26):1,(2,14):2,(3,10):2,(4,16):2}
    for i,j in combinations(range(59),2):
        x=f[i][j].copy()
        x.pop(59,None)
        if (i,j) in a0:
            x[59]=a0[i,j]
        f[i][j]=f[j][i]=x
    assert rank(x for r in f for x in r)==60
    return f

F=negative()
squares=[{} for _ in I]
for i,y in {3:{0:2},7:{7:3,8:2},8:{8:1},9:{9:1},22:{40:1,39:2},
            23:{38:1,39:1},59:{59:1}}.items():
    squares[i]=y

def induce():
    @lru_cache(None)
    def act(i,w):
        if i==59:
            return {w:1}
        j=(w & -w).bit_length()-1 if w else 60
        if i<7 and i<j:
            return {w|1<<i:1}
        if not w:
            return {0:2 if i==7 else 1} if i in (7,8) else {}
        u=w^(1<<j)
        r={}
        if i==j:
            for x,y in squares[i].items():
                add(r,act(x,u),y)
            return r
        for x,y in F[i][j].items():
            add(r,act(x,u),y)
        for x,y in act(i,u).items():
            add(r,act(j,x),y)
        return r
    M=[[act(i,w) for w in range(128)]for i in I]
    def apply(i,j,k):
        return combine(M[j][k],M[i])
    for i in I:
        for j in range(i,60):
            col=M[i] if j==i else M[j]
            for k in range(128):
                v=combine(col[k],M[i])
                if i!=j:
                    add(v,apply(j,i,k))
                for h,c in (squares[i] if i==j else F[i][j]).items():
                    add(v,M[h][k],c)
                assert not v,(i,j,k)
    print("Induced module: all commutators and squares on 128 columns OK")
    return M

def factors():
    M=induce()
    piv={}
    B=[]
    def eliminate(y):
        for j in sorted(piv,reverse=True):
            if j in y:
                add(y,piv[j],y[j])
    def insert(x):
        v=x.copy()
        v[-len(B)-1]=1
        eliminate(v)
        if max(v)>=0:
            assert put(piv,v)
            B.append(x)
    insert({26:1,34:2,44:1,82:3,100:3})
    for w in B:
        for i in range(1,22):
            insert(combine(w,M[i]))
    assert len(B)==64
    insert({0:1})
    for i in range(128):
        insert({i:1})
    assert len(B)==128 and B[64]=={0:1}
    def coords(y):
        eliminate(y)
        assert all(j<0 for j in y)
        return {-1-j:v for j,v in y.items()}
    for o in (0,64):
        def restrict(y):
            v=coords(y)
            if o==0:
                assert all(i<64 for i in v)
            return {i-o:b for i,b in v.items()if i>=o}
        yield [[restrict(combine(w,op))for w in B[o:o+64]] for op in M]

def null(piv,n):
    for i in range(n):
        if i in piv:
            continue
        x={i:1}
        for j,r in sorted(piv.items()):
            v=reduce(xor,(mul[c][x.get(l,0)] for l,c in r.items()),0)
            if v:
                x[j]=v
        yield x

def moment(M):
    # The stabilizer of the line of the first vector w, and f(v)=[w,v].
    stab={}
    for j in range(1,64):
        put(stab,{i:op[0].get(j,0)for i,op in enumerate(M)})
    piv={}
    for x in I:
        put(piv,{x:1})
    for y in null(stab,60):
        d=combine(y,[op[0]for op in M]).get(0,0)
        a=[combine(y,F[l])for l in I]
        for j in range(64):
            v={}
            for i,c in y.items():
                add(v,M[i][j],c)
            add(v,{j:d})
            rows=[{60*k+l:c for k,c in v.items()} for l in I]
            for k,r in enumerate(a):
                for l,c in r.items():
                    add(rows[l],{60*j+k:c})
            for row in rows:
                if row:
                    put(piv,row)
    assert len(piv)==3839
    f,=null(piv,3840)
    print("Line stabilizer",60-len(stab),"rank",len(piv),
          "free entry",divmod(next(iter(f)),60))
    B=[[{} for _ in range(64)]for _ in range(64)]
    for k,c in f.items():
        B[0][k//60][k%60]=c
    # Propagate by equivariance. Use only a row with one unknown term.
    active=[0]
    for i in active:
        for x in range(1,22):
            v=M[x][i]
            missing=[k for k in v if k not in active]
            if len(missing)!=1:
                continue
            k=missing[0]
            active.append(k)
            for j in range(64):
                r=combine(B[i][j],F[x])
                add(r,combine(M[x][j],B[i]))
                for y,c in v.items():
                    if y!=k:
                        add(r,B[y][j],c)
                add(B[k][j],r,inv[v[k]])
    assert len(active)==64
    assert rank(x for row in B for x in row)==60
    return B

def table(M):
    b=moment(M)
    def shift(v):
        return {60+i:c for i,c in v.items()}
    T=[x+list(map(shift,y)) for x,y in zip(F,M)]
    T.extend([[shift(r[i]) for r in M]+v for i,v in enumerate(b)])
    return T

def verify(tab):
    for i,row in enumerate(tab):
        assert not row[i]
        for j,t in enumerate(row):
            assert t==tab[j][i]
    count=0
    for i,j,k in combinations(range(124),3):
        v=combine(tab[i][j],tab[k])
        add(v,combine(tab[j][k],tab[i]))
        add(v,combine(tab[k][i],tab[j]))
        assert not v,(i,j,k)
        count+=1
    assert count==310124
    # Solve the adjoint square equations, using only the 60 even operators.
    piv={}
    for i,op in enumerate(tab[:60]):
        r={(j,k):c for j,col in enumerate(op) for k,c in col.items()}
        r[-1,i]=1
        assert put(piv,r)
    sq=[]
    for i,op in enumerate(tab):
        r={(j,k):c for j,col in enumerate(op) for k,c in combine(col,op).items()}
        for p in sorted(piv,reverse=True):
            if p in r:
                add(r,piv[p],r[p])
        assert all(j==-1 for j,k in r)
        sq.append({k:c for (j,k),c in r.items()})
    assert sq[:60]==squares
    print("Jacobi triples",count,"all 124 squares OK")
    return sq

def h2(B):
    # Only degree zero for ad z. Variables correspond to unordered pairs
    # in F or W. Inputs are triples in FFF and FWW.
    piv={}
    for i,j,k in combinations(range(124),3):
        if ((i>=60)+(j>=60)+(k>=60))%2:
            continue
        row={}
        for x,y,z in [(i,j,k),(j,k,i),(k,i,j)]:
            for p,c in B[x][y].items():
                if p!=z:
                    h=min(p,z)*128+max(p,z)
                    row[h]=row.get(h,0)^c
        if row:
            put(piv,row)
    dim=3786-60-len(piv)
    print("rank of cocycle equations",len(piv),"H2 dimension",dim)
    return dim

if __name__=="__main__":
    other={54:3,7:5,42:7,27:3,35:5,37:2,1:2,6:7,25:3,58:5,4:6,43:4,20:5,50:7,14:1}
    for j,M in enumerate(factors()):
        T=table(M)
        sq=verify(T)
        torus(T,sq,mul,other)
        assert h2(T)==15-j
        if '--export' in sys.argv:
            export(T,'negative124_'+str(j)+'.txt')
    assert h2(build(0))==14
