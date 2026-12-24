"""Notes 98-100. Filtered brackets in dimension 31, exact arithmetic in F8.

A weight is a bit mask, h denotes a binary toral basis vector.
G is the graded table. A, BB, CC are the next three terms, with
coefficient index 0 the particular solution and positive indices
the free parameters. Calling full((1,2,4), lam, 0) returns the table.
"""
from check_image31 import System, V, T, m, inv, add, inc, bits
from itertools import combinations, product
if not __debug__:
    raise RuntimeError("Run without -O")
from itertools import combinations_with_replacement as cw
def det(i,j,k):return int(0 not in (i,j,k,i^j,i^k,j^k,i^j^k))
def model3(d,lam,eps):
    def b(i,j):
        v=0
        for a,w in zip((1,2,4),d):v^=m(det(i,j,a),w)
        return v
    def t(i,j):
        x=next(k for k in V if k!=i)
        y=next(k for k in V if k not in (i,x,i^x))
        return m(inv(b(i,x)),lam,det(i,x,j))^int(j in (i,i^x))^m(inv(b(i,x)),b(x,y),det(i,x,j))^int(j in (i^y,i^x^y))
    def c(i,j,k):return (b(i,k) if eps else b(j,k))^m(lam,det(i,j,k))
    def v(x,j):
        i,r=x
        return t(i,j) if r=='t' else b(i,j) if r=='s' else int(bool(i&j))
    def vec(i,f):
        if not i:return {(a,'h'):f(a) for a in (1,2,4) if f(a)}
        z=next(j for j in V if j!=i)
        a=f(i);u=m(inv(b(i,z)),f(z)^m(t(i,z),a))
        return {(i,r):y for r,y in zip('ts',(a,u)) if y}
    def br(x,y):
        (i,r),(j,s)=sorted((x,y),key=lambda q:'hsteu'.index(q[1]))
        if r=='h':return {(j,s):1} if s!='h' and i&j else {}
        if r in 'st':
            if s in 'st':return vec(i^j,lambda a:m(v((i,r),j),v((j,s),a))^m(v((j,s),i),v((i,r),a)))
            z=v((i,r),j)^m((eps if s=='u' else 1^eps),v((i,r),i))
            return {(i^j,s):z} if i!=j and z else {}
        if r=='e' and s=='u':return vec(i^j,lambda a:c(i,j,a))
        return {}
    return br,b,t
basis3=list(product(V,'estu'))
H3=[(a,'h') for a in (1,2,4)]
wt3=lambda x:0 if x[1]=='h' else x[0]
deg=lambda x:{'u':-1,'s':0,'t':0,'e':1,'h':0}[x[1]]
def NN(x):
    i,r=x
    return {(i,'e' if r=='t' else 's'):1} if r in 'tu' else {}
def test1(d,lam,eps):
    br,b,t=model3(d,lam,eps)
    S=System()
    S.var('one')
    G={}
    F={}
    for x,y in product(basis3+H3,repeat=2):G[x,y]=br(x,y);F[x,y]={}
    for x,y in combinations(basis3,2):
        i=wt3(x)^wt3(y)
        r=deg(x)+deg(y)+1
        if not i and set((x[1],y[1]))!=set('tu'):continue
        for w in ([(i,s) for s in 'estu'] if i else H3):
            if deg(w)==r:F[x,y][w]={S.var((x,y,w)):1}
        F[y,x]=F[x,y]
        if not i:
            row={0:1}
            for h,z in zip(H3,d):inc(row,F[x,y][h],z)
            S.row(row)
    def eq(x,y,z):
        a={}
        for i,j,k in ((x,y,z),(y,z,x),(z,x,y)):
            for h,c in G[j,k].items():
                for w,v in F[i,h].items():inc(a.setdefault(w,{}),v,c)
            for h,v in F[j,k].items():
                for w,c in G[i,h].items():inc(a.setdefault(w,{}),v,c)
        for r in a.values():S.row(r)
    for x,y in combinations(basis3,2):
        a={}
        for z,r in F[x,y].items():
            for w in NN(z):inc(a.setdefault(w,{}),r)
        for z in NN(y):
            for w,r in F[x,z].items():inc(a.setdefault(w,{}),r)
        for z in NN(x):
            for w,r in F[y,z].items():inc(a.setdefault(w,{}),r)
        for r in a.values():S.row(r)
    for x,y,z in combinations(basis3,3):eq(x,y,z)
    assert len(S.keys)==337 and len(S.rows)==318+eps
    assert (0 in S.rows)==bool(eps)
    print("lambda,epsilon",lam,eps,"first rank",len(S.rows),"consistent",not eps)
    return S,G,F
def second(d,lam,eps):
    S,G,F=test1(d,lam,eps)
    R=System()
    rr=[]
    def change(x):
        i,r=x
        return {(i,u):{R.var((i,v)):1} for u,v in {'u':[('t','a'),('s','b')],'s':[('e','a')],'t':[('e','c')],'e':[]}[r]}
    for x,y in combinations(basis3,2):
        a={}
        for h,c in G[x,y].items():
            if h in H3:continue
            for w,v in change(h).items():inc(a.setdefault(w,{}),v,c)
        for i,j in ((x,y),(y,x)):
            for h,v in change(i).items():
                for w,c in G[j,h].items():inc(a.setdefault(w,{}),v,c)
        for w,r in a.items():
            n=len(R.rows)
            rr.append(((x,y,w),r.copy()))
            R.row(r)
            if n<len(R.rows):S.row(dict(F[x,y][w]))
    global first_changes
    first_changes=(R,rr)
    free=S.proj(len(S.keys))
    assert len(R.rows)==18
    if eps:
        assert not free
        return
    assert free==[0]
    sol=[S.sol(i) for i in free]
    P=range(len(sol))
    U=System()
    Q={k:U.var(k) for k in cw(P,2)}
    A={};B={}
    for x,y in product(basis3+H3,repeat=2):
        B[x,y]={}
        A[x,y]={}
        for z,r in F[x,y].items():
            for p in P:
                for k,c in r.items():
                    add(A[x,y].setdefault(z,{}),p,T[c][sol[p].get(list(S.keys)[k],0)])
    for x,y in combinations(basis3,2):
        i=wt3(x)^wt3(y)
        r=deg(x)+deg(y)+2
        if not i:continue
        for w in [(i,s) for s in 'estu']:
            if deg(w)==r:B[x,y][w]={U.var((x,y,w)):1}
        B[y,x]=B[x,y]
    def eq(x,y,z):
        a={}
        for i,j,k in ((x,y,z),(y,z,x),(z,x,y)):
            for h,c in G[j,k].items():
                for w,v in B[i,h].items():inc(a.setdefault(w,{}),v,c)
            for h,v in B[j,k].items():
                for w,c in G[i,h].items():inc(a.setdefault(w,{}),v,c)
            for h,v in A[j,k].items():
                for w,r in A[i,h].items():
                    for p,c in v.items():
                        for q,l in r.items():add(a.setdefault(w,{}),Q[min(p,q),max(p,q)],T[c][l])
        for r in a.values():U.row(r)
    for x,y in combinations(basis3,2):
        a={}
        for z,r in B[x,y].items():
            for w in NN(z):inc(a.setdefault(w,{}),r)
        for z in NN(y):
            for w,r in B[x,z].items():inc(a.setdefault(w,{}),r)
        for z in NN(x):
            for w,r in B[y,z].items():inc(a.setdefault(w,{}),r)
        for r in a.values():U.row(r)
    for x,y,z in combinations(basis3,3):eq(x,y,z)
    assert len(U.keys)==127 and len(U.rows)==117 and 0 not in U.rows
    return S,U,sol,G,A,B


def third(d,lam,eps):
    S,U,sol,G,A,B=second(d,lam,eps)
    R=System()
    rr=[]
    def change(x):
        i,r=x
        return {(i,'e'):{R.var(i):1}} if r=='u' else {}
    for x,y in combinations(basis3,2):
        a={}
        for h,c in G[x,y].items():
            for w,v in change(h).items():inc(a.setdefault(w,{}),v,c)
        for i,j in ((x,y),(y,x)):
            for h,v in change(i).items():
                for w,c in G[j,h].items():inc(a.setdefault(w,{}),v,c)
        for w,r in a.items():
            n=len(R.rows)
            rr.append(((x,y,w),r.copy()))
            R.row(r)
            if n<len(R.rows):U.row(dict(B[x,y][w]))
    global second_changes
    second_changes=(R,rr)
    free=U.proj(len(U.keys))
    assert len(R.rows)==7 and len(free)==3 and free[0]==0
    sol2=[U.sol(i) for i in free]
    P=range(len(sol2))
    W=System()
    for p in P:W.var(p)
    C={};BB={}
    for x,y in product(basis3+H3,repeat=2):
        C[x,y]={}
        BB[x,y]={}
        for z,r in B[x,y].items():
            for p in P:
                for k,c in r.items():
                    add(BB[x,y].setdefault(z,{}),p,T[c][sol2[p].get(list(U.keys)[k],0)])
    for i,j in combinations(V,2):
        x=(i,'u');y=(j,'u')
        C[x,y]=C[y,x]={(i^j,'e'):{W.var((x,y,(i^j,'e'))):1}}
    def eq(x,y,z):
        a={}
        for i,j,k in ((x,y,z),(y,z,x),(z,x,y)):
            for h,c in G[j,k].items():
                for w,v in C[i,h].items():inc(a.setdefault(w,{}),v,c)
            for h,v in C[j,k].items():
                for w,c in G[i,h].items():inc(a.setdefault(w,{}),v,c)
            for h,v in A[j,k].items():
                for w,r in BB[i,h].items():inc(a.setdefault(w,{}),r,v.get(0,0))
            for h,v in BB[j,k].items():
                for w,r in A[i,h].items():inc(a.setdefault(w,{}),v,r.get(0,0))
        for r in a.values():W.row(r)
    for x,y,z in combinations(basis3,3):eq(x,y,z)
    assert len(W.keys)==24 and len(W.rows)==20 and W.proj(len(W.keys))==[0,1,2,3]
    return G,A,BB,C,W


def fourth(d,lam,eps):
    G,A,BB,C,W=third(d,lam,eps)
    free=W.proj(len(W.keys))
    P=range(len(free))
    sol3=[W.sol(i) for i in free]
    Q=System()
    for i in P:Q.var((0,i))
    CC={}
    for x,y in product(basis3+H3,repeat=2):
        CC[x,y]={}
        for z,r in C[x,y].items():
            for p in P:
                for k,c in r.items():
                    add(CC[x,y].setdefault(z,{}),p,T[c][sol3[p].get(list(W.keys)[k],0)])
    for x,y,z in combinations([(i,'u') for i in V],3):
        a={}
        for i,j,k in ((x,y,z),(y,z,x),(z,x,y)):
            for b1,b2 in ((A,CC),(BB,BB),(CC,A)):
                for h,v in b1[j,k].items():
                    for w,r in b2[i,h].items():
                        for p,c in v.items():
                            for q,l in r.items():add(a.setdefault(w,{}),Q.var((min(p,q),max(p,q))),T[c][l])
        for r in a.values():Q.row(r)
    # The free coefficient of degree 3 has index 3.
    # It enters the last equation with a nonzero coefficient.
    assert (0,3) in Q.keys and any(Q.keys[0,3] in row for row in Q.rows.values())
    assert len(Q.rows)==1 and all(0 not in row for row in Q.rows.values())
    return G,A,BB,CC


def deriv(d,lam,eps):
    G,A,BB,CC=fourth(d,lam,eps)
    R,_=first_changes
    null=[R.sol(i) for i in R.proj(len(R.keys))]
    S,rows=second_changes
    TT=System()
    for k in range(7):TT.var(k)
    F=[]
    for p,D in enumerate(null):
        def change(x):
            i,r=x
            return {(i,u):D.get((i,v),0) for u,v in {'u':[('t','a'),('s','b')],'s':[('e','a')],'t':[('e','c')],'e':[],'h':[]}[r]}
        a={}
        for x,y in combinations(basis3,2):
            for h,c in A[x,y].items():
                for w,v in change(h).items():add(a.setdefault((x,y,w),{}),0,m(v,c.get(0,0)))
            for i,j in ((x,y),(y,x)):
                for h,v in change(i).items():
                    for w,c in A[j,h].items():add(a.setdefault((x,y,w),{}),0,m(v,c.get(0,0)))
            for h,v in change(x).items():
                for l,c in change(y).items():
                    for w,wc in G[h,l].items():add(a.setdefault((x,y,w),{}),1,m(v,c,wc))
        F.append(a)
    for k,v in rows:
        a=v.copy()
        for p,f in enumerate(F):add(a,7+p,f.get(k,{}).get(0,0))
        TT.row(a)
    assert len(null)==3 and len(TT.rows)==9
    print("changes in degree one 18, second rank 117, tangent rank 9, final rank 21")
    return G,A,BB,CC


def full(d,lam,eps):
    G,A,BB,CC=deriv(d,lam,eps)
    g={}
    for x,y in product(basis3+H3,repeat=2):
        a=g[x,y]=G[x,y].copy()
        for b in (A,BB,CC):
            for h,c in b[x,y].items():add(a,h,c.get(0,0))
    for x,y,z in combinations(basis3+H3,3):
        a={}
        for i,j,k in ((x,y,z),(y,z,x),(z,x,y)):
            for h,c in g[j,k].items():inc(a,g[i,h],c)
        assert not a,(x,y,z,a)
    for x in basis3:
        sq={}
        for y in basis3+H3:
            a={}
            for h,c in g[x,y].items():inc(a,g[x,h],c)
            assert not a or list(a)==[y]
            if y[0] in (1,2,4) and y[1]=='e':sq[y[0]]=a.get(y,0)
            if y[1]!='h':
                v=0
                for i in bits(y[0]):v^=sq[i]
                assert v==a.get(y,0)
    S=System()
    for x,y in combinations(basis3,2):
        a={}
        for h,c in g[x,y].items():
            if h in H3:continue
            for r in 'estu':
                w=(h[0],r)
                add(a.setdefault(w,{}),S.var((h,w)),c)
        for i,j in ((x,y),(y,x)):
            for r in 'estu':
                h=(i[0],r)
                for w,c in g[h,j].items():add(a.setdefault(w,{}),S.var((i,h)),c)
        for r in a.values():S.row(r)
    assert len(S.keys)==112 and len(S.rows)==108
    # Inspect the intrinsic data used to start the switch calculations.
    br,b,t=model3(d,lam,eps)
    for x,y in product(basis3+H3,repeat=2):
        assert g[x,y]==g[y,x]
        if x==y:assert not g[x,y]
        a={}
        for h,c in g[x,y].items():inc(a,NN(h),c)
        for h in NN(x):inc(a,g[h,y])
        for h in NN(y):inc(a,g[x,h])
        assert not a
    for i in V:
        e,s,t0,u=[(i,r) for r in 'estu']
        assert g[e,u]==g[s,t0] and not g[e,t0] and not g[s,u] and not g[e,s]
        a=0
        for h,c in zip(H3,d):a^=m(c,g[t0,u].get(h,0))
        assert a==1
        for j in V:
            if i==j: continue
            assert g[s,(j,'u')].get((i^j,'u'),0)==b(i,j)
            assert g[t0,(j,'u')].get((i^j,'u'),0)==t(i,j)
            for x in [s,t0,e]:
                a={}
                for h,c in g[x,(j,'u')].items():inc(a,g[x,h],c)
                ref=b(i,j) if x==s else t(i,j) if x==t0 else 0
                assert a.get((j,'u'),0)==(m(ref,ref)^(ref if x==t0 else 0))
    print("4495 triples, homogeneous squares, N, graded actions OK. Der dimension 32")
    return g


if __name__=="__main__":
    for lam in (0,1):
        second((1,2,4),lam,1)
        full((1,2,4),lam,0)
