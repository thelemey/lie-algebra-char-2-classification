"""Note 262. Change of section and ranks of the two systems from 259.
Python 3 without -O. Needs model124.py and graded59_257.txt.
"""
from model124 import (I, std, mul, inv, add, combine, bracket, rank, put,
                      build, read_even, seed, cocycle, combinations)
from functools import reduce
from operator import xor

D={4:{16:6,20:5},5:{15:6,19:5},6:{12:3},7:{28:1,59:2},8:{28:5,59:1},
   11:{25:3},14:{32:5,36:5},17:{31:5,35:5},18:{32:6,36:6},21:{31:6,35:6},
   22:{43:6},23:{43:3},27:{39:6},30:{51:3},33:{50:3},34:{51:3},37:{50:3},
   42:{54:3},45:{57:3},48:{56:3}}
for n in range(64):
    if n & 32 and not n & 1:
        D[n+60]={n-31+60:5}

def isomorphism():
    # f_t=1+tD : L_t -> L_0. Both sides have degree at most two.
    L=build(0)
    assert all(not combine(c,[D.get(i,{}) for i in range(124)]) for c in D.values())
    for t in (1,2):
        B=build(t)
        f=[]
        for i in range(124):
            v={i:1}
            add(v,D.get(i,{}),t)
            f.append(v)
        for i,j in combinations(range(124),2):
            assert bracket(L,f[i],f[j])==combine(B[i][j],f)
    print("L_t -> L_0: D^2=0, 7626 bracket identities at 1 and 2 (zero automatic)")

A=read_even()
sq0=[{} for _ in I]
for i,y in {3:{0:2},7:{7:3,8:2},8:{8:1},9:{9:1},22:{40:1,39:2},
            23:{38:1,39:1},59:{59:1}}.items():
    sq0[i]=y

def sq(x):
    v={}
    for i,c in x.items():
        add(v,sq0[i],mul[c][c])
        for j,d in x.items():
            if j>i and A[i][j]:
                add(v,A[i][j],mul[c][d])
    return v

def change():
    for k,r,delta in [(1,47,{5:{57:1}}),(2,46,{4:{56:1}}),(3,43,{})]:
        for t in range(1,5): # degree <=4, fifth point 0 automatic
            f=[]
            for i in I:
                v={i:1}
                add(v,A[r][i],t)
                add(v,delta.get(i,{}),mul[t][t])
                f.append(v)
                for j in (1,2,3,7,8):
                    assert v.get(j,0)==int(j==i)
            for i,j in combinations(I,2):
                assert bracket(A,f[i],f[j])==combine(A[i][j],f)
            for i in I:
                v=sq(f[i])
                add(v,combine(sq0[i],f))
                assert v==({59:mul[5][mul[t][t]]} if i==k else {})
    print("Three triangular automorphisms, all bracket and square identities: OK")

def square(x):
    s=sq(x)
    s.pop(59,None)
    return s

def dot(a,b):
    return reduce(xor,(mul[c][d] for c,d in zip(a,b)),0)

def mm(X,Y):
    return [[dot(row,col) for col in zip(*Y)]for row in X]

def invmat(a):
    n=len(a)
    M=[r+[int(i==j) for j in range(n)] for i,r in enumerate(a)]
    for i in range(n):
        k=next(k for k in range(i,n) if M[k][i])
        M[i],M[k]=M[k],M[i]
        M[i]=[mul[inv[M[i][i]]][u] for u in M[i]]
        for k in range(n):
            if k!=i:
                M[k]=[x^mul[M[k][i]][y]for x,y in zip(M[k],M[i])]
    return [r[n:] for r in M]

def root(a):
    return mul[mul[a][a]][mul[a][a]]

def eigen(x,l):
    cols=[bracket(A,x,std[i])for i in range(59)]
    piv={}
    for j in range(59):
        row={i:v.get(j,0)for i,v in enumerate(cols)}
        row[j]^=l
        put(piv,row)
    for i in range(59):
        if i not in piv:
            v={i:1}
            for h,row in sorted(piv.items()):
                c=reduce(xor,(mul[b][v.get(j,0)] for j,b in row.items()),0)
                if c:
                    v[h]=c
            yield v

def nilpart(op):
    a=mm(op,op)
    assert all(a[i][j]==(a[0][0] if i==j else 0)for i in range(8)for j in range(8))
    s=root(a[0][0])
    return s,[[c^(s if i==j else 0)for j,c in enumerate(r)]for i,r in enumerate(op)]

def moore(i):
    return [i,mul[i][i],root(i)]

def rows(x):
    T=[x,square(x),square(square(x))]
    assert square(T[2])==x and rank(T)==3
    piv={}
    for i,v in enumerate(T):
        put(piv,{**v,-1-i:1})
    def coord(y):
        r=y.copy()
        r.pop(59,None)
        for i,w in sorted(piv.items(),reverse=True):
            if i in r:
                add(r,w,r[i])
        assert all(i<0 for i in r)
        return [r.get(-1-i,0) for i in range(3)]
    assert len(list(eigen(x,0)))==3
    for i in range(1,8):
        W=list(eigen(x,i))
        assert len(W)==8
        j=next(j for j in range(1,8) if j!=i)
        k=next(k for k in range(1,8) if k not in (i,j,i^j))
        table=[[bracket(A,y,z) for z in W] for y in W]
        coc=[[v.get(59,0)for v in r]for r in table]
        gram=[[coord(v)for v in r]for r in table]
        forms={l:[[dot(moore(l),v)for v in r]for r in gram]for l in range(1,8)if l!=i}
        for mat in forms.values():
            assert rank(dict(enumerate(r))for r in mat)==8
        bi=invmat(forms[j])
        d,N=nilpart(mm(bi,forms[k]))
        e,M=nilpart(mm(bi,coc))
        assert mm(N,M)==mm(M,N)
        bmn=mm(coc,N)
        assert all(bmn[h][h]==0 for h in range(8))
        assert all(bmn[h][g]==bmn[g][h] for h,g in combinations(range(8),2))
        B=invmat([moore(i),moore(j),moore(k)])
        def tor(v):
            return combine({a:dot(r,v) for a,r in enumerate(B)},T)
        t0=tor([1,0,0])
        h=tor([0,1,d])
        t1=tor([0,0,1])
        for kind,op in enumerate((N,M)):
            for num,col in enumerate(zip(*op)):
                y=combine(dict(enumerate(col)),W)
                b=coord(square(y))
                q=dot(moore(j),b)
                p=dot(moore(k),b)^mul[mul[d][d]][q]
                assert kind or not p
                r=y.copy()
                add(r,h,root(q))
                add(r,t1,root(p))
                assert not square(r)
                # Check that central coordinates Q(e_i)=0 solve (1) of 259.
                # This uses ordinary polarization of the current cocycle.
                c=bracket(A,t0,y).get(59,0)
                val=mul[c][c]^mul[mul[e][e]][q]^sq(y).get(59,0)
                val^=mul[q][sq(h).get(59,0)]^mul[p][sq(t1).get(59,0)]
                if not kind:
                    v=combine({j:row[num] for j,row in enumerate(M)},W)
                    u=coord(square(v))
                    val^=dot(moore(k),u)^mul[mul[d][d]][dot(moore(j),u)]
                assert val==0
                yield kind,r

def constraints():
    other={54:3,7:5,42:7,27:3,35:5,37:2,1:2,6:7,25:3,58:5,4:6,43:4,20:5,50:7,14:1}
    full,first={},{}
    for x in [seed,other]:
        for kind,v in rows(x):
            assert all(i not in v for i in (1,2,3))
            assert mul[2][v.get(7,0)]==v.get(8,0)
            put(full,v)
            if not kind:
                put(first,v)
        print("Ranks (first, both)",len(first),len(full))
    assert len(full)==55
    # Change only the central entry, then restore the original table.
    from orbit262 import reps
    initial=read_even()
    for i,j in combinations(range(59),2):
        a=A[i][j].copy()
        a.pop(59,None)
        if (i,j) in reps[0]:
            a[59]=reps[0][i,j]
        A[i][j]=A[j][i]=a
    full={}
    for x in [seed,other]:
        for _,v in rows(x):
            assert not set(v).intersection((0,2,3,4))
            put(full,v)
        print("Negative orbit, rank",len(full))
    assert len(full)==55
    A[:]=initial

if __name__=="__main__":
    isomorphism()
    change()
    constraints()
