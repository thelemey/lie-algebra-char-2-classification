"""Note 101. A torus of generic polar ranks in the odd exterior model.
Lists of four coefficients refer to the current weight basis. All
operations including the square roots use F8, with alpha encoded as 2.
"""
from itertools import product
from check_image31 import V,T,m,inv,add,inc,bits,System
if not __debug__:
    raise RuntimeError("Run without -O")
from check_odd_exterior import poisson,contract
sectors=[[1,2,4]+([7] if i else []) for i in range(8)]
basis=[(i,s) for i in range(8) for s in sectors[i]]
bl=[[x for x in basis if x[0]==i] for i in range(8)]
H=bl[0]
g={}
for x,y in product(basis,repeat=2):
    i,s=x;j,t=y
    p=1<<s;q=1<<t
    z=poisson(i,p^contract(i,p),j,q^contract(j,q))
    g[x,y]={(i^j,h):1 for h in sectors[i^j] if z>>h&1}
def br(x,y):
    a={}
    for i,c in x.items():
        for j,d in y.items():inc(a,g[i,j],T[c][d])
    return a
def ev(v,i):
    a=0
    for bit in bits(i):a^=v.get((0,bit),0)
    return a
def square(y):
    s={}
    for a,h in zip((1,2,4),H):
        v=J[a][0]
        x=next(iter(v))
        w=br(y,br(y,v))
        c=m(w.get(x,0),inv(v[x]))
        val={}
        inc(val,v,c)
        assert val==w
        add(s,h,c)
    return s
def switch(i,co):
    global J
    x={}
    for c,y in zip(co,J[i]):inc(x,y,c)
    sq=square(x)
    p={}
    for h in H:
        c=sq.get(h,0)
        if c and c not in (2,4,6):return False
        if c:add(p,h,next(a for a in range(8) if a^m(a,a)==c))
    assert not ev(p,i)
    tmp=[]
    for j in range(8):
        out=[]
        for index,y in enumerate(J[j]):
            v=y.copy()
            if j:
                inc(v,br(x,y),inv(1^ev(p,j)))
            elif H[index][1]&i:
                inc(v,x)
                for h,z0 in zip(H,J[0]):inc(v,z0,p.get(h,0))
            out.append(v)
        tmp.append(out)
    J=tmp
    return True
def coords():
    R=System()
    for i,h in enumerate(J[0]):
        v={basis.index(k)+3:c for k,c in h.items()}
        v[i]=1;R.row(v)
    def f(a):
        v={basis.index(k)+3:c for k,c in a.items()}
        while v and max(v)>=3:inc(v,R.rows[max(v)],v[max(v)])
        return {H[i]:c for i,c in v.items()}
    return f
def pfs():
    f=coords()
    D={}
    for i in V:
        P={}
        for j in V:
            if i==j:continue
            u=J[i]
            def B(x,y):return ev(f(br(u[x],u[y])),j)
            v=m(B(0,1),B(2,3))^m(B(0,2),B(1,3))^m(B(0,3),B(1,2))
            if not v:return False
            P[j]=m(v,v,v,v)
        D[i]=P
    return D

def compute():
    global J
    J=[[{x:1} for x in block] for block in bl]
    ops=[(1,[0,2,2,7]),(2,[2,2,1,6]),(4,[0,3,5,7]),(1,[6,4,1,6])]
    assert not pfs()
    for i,c in ops:
        assert switch(i,c)
        for index,block in enumerate(J):
            for v in block:
                for h,t in zip(H,J[0]):
                    assert br(t,v)==(v if h[1]&index else {})
    R=System()
    for i,block in enumerate(J):
        for v in block:
            R.row({basis.index(k):c for k,c in v.items()})
            for h,t in zip(H,J[0]):
                assert br(t,v)==(v if h[1]&i else {})
    assert len(R.rows)==31
    pf=pfs()
    assert pf
    d=(m(pf[2][4],inv(pf[2][1])),m(pf[1][4],inv(pf[1][2])),1)
    def beta(i,j):
        a=0
        for c,h in zip(d,(1,2,4)):
            if h not in (i,j,i^j):a^=c
        return a if i and j and i!=j else 0
    f=coords()
    def central(x,y):return f(br(x,y))
    def delta(z):
        a=0
        for h,c in zip(H,d):a^=m(z.get(h,0),c)
        return a
    E={}
    for i in V:
        U=J[i]
        j=next(j for j in V if j!=i)
        for k in V:
            if k!=i:assert m(pf[i][k],beta(i,j))==m(pf[i][j],beta(i,k))
        S=System()
        for v in U:
            S.row({a:c for a,w in enumerate(U) if (c:=delta(central(v,w)))})
        free=S.proj(4)
        assert len(free)==2
        def kernel(p):
            x={}
            sol={p:1}
            for h,row in sorted(S.rows.items()):
                for k,c in row.items():
                    if k!=h:add(sol,h,m(c,sol.get(k,0)))
            for a,w in enumerate(U):inc(x,w,sol.get(a,0))
            return x
        x,y=map(kernel,free)
        a,b=ev(square(x),j),ev(square(y),j)
        if not a:
            x,y=y,x
            a,b=b,a
        assert a
        inc(y,x,m(*([m(b,inv(a))]*4)))
        assert not square(y)
        E[i]=y
        s={}
        inc(s,x,m(beta(i,j),inv(m(a,a,a,a))))
        for k in V:assert ev(square(s),k)==m(beta(i,k),beta(i,k))
        # The two scalar equations make t commute with E and give [s,t]=h_i.
        A=System()
        for v,c in ((y,0),(s,beta(i,j))):
            row={0:c} if c else {}
            for h,w in enumerate(U):add(row,h+1,ev(central(v,w),j))
            A.row(row)
        assert 0 not in A.rows and len(A.rows)==2
        t={}
        sol={0:1}
        for h,row in sorted(A.rows.items()):
            for k,c in row.items():
                if k!=h:add(sol,h,m(c,sol.get(k,0)))
        for h,w in enumerate(U):inc(t,w,sol.get(h+1,0))
        assert not central(y,t)
        for k in V:assert ev(central(s,t),k)==beta(i,k)
        if i==1:s1,t1=s,t
    def a(j):
        k=1^j
        def pr(x):return ev(central(E[k],x),1)
        for v in J[j]:
            y=pr(br(s1,v))
            if y:
                return m(beta(1,j),pr(br(t1,v)),inv(y))
        raise AssertionError
    assert a(2)^a(4)^a(6)==0
    lam=d[0]^m(d[1],a(2))^m(d[2],a(4))
    assert d==(7,3,1) and lam==2
    print("31 independent weight vectors, 42 nonsingular forms, D",d,"actions",a(2),a(4),a(6),"lambda",lam)
if __name__=='__main__':compute()
