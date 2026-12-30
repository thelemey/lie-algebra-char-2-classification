"""Construct the two remaining tables of dimension 508 (D and P).
Codes in GF(8) and the indexing conventions are those of Note 260.
"""
from model124 import mul, inv, I, add, combine, put, bracket, export, combinations
from negative124 import null
from twist270 import models,W
from up272 import drifts
from orbit262 import correction
from series268 import power

weights=range(1,8)
off=[64*a-4 for a in range(8)]
sqrt=[0]+[power(x,4) for x in weights]
def scale(v,c):
    return {i:mul[t][c] for i,t in v.items()} if c else {}

def invert(H):
    p={}
    for i,x in enumerate(H):assert put(p,{**x,-1-i:1})
    Z=[]
    for i in range(len(H)):
        v={i:1}
        while v and max(v)>=0:
            k=max(v);add(v,p[k],v[k])
        Z.append({-1-j:t for j,t in v.items()})
    return Z

def twist(tag,a,T,s):
    A=[{i:1} for i in I]
    u=a>>1
    if tag=='P':
        v=mul[inv[mul[3][a]]][a>>2]
        for j in I:add(A[j],T[43][j],v)
    elif tag=='D':
        v=mul[u][inv[a]]
        t=sqrt[mul[a>>2][inv[u]]]
        D=drifts()[1]
        for j in I:
            add(A[j],T[18][j],t)
            add(A[j],correction[18].get(j,{}),mul[t][t])
            add(A[j],combine(A[j],D),v)
    else:
        raise ValueError("use D or P")
    H=[{k:mul[t][power(a,s[k])]for k,t in v.items()}for v in A]
    assert H[59]=={59:a}
    for i,j in combinations(I,2):
        assert combine(T[i][j],H)==bracket(T,H[i],H[j])
    return H

def action(H,R):
    return [[combine(v,[op[j]for op in R]) for j in W]for v in H]

def stab(R):
    p={}
    for y in range(1,64):
        put(p,{i:c for i in I if (c:=R[i][0].get(y,0))})
    return list(null(p,60))

def hom(A,B,C):
    # On a cyclic vector, use the full stabilizer of its line.
    p={}
    for x in stab(A):
        def op(R):return [combine(x,[v[j]for v in R])for j in W]
        u=op(A)[0]
        assert not set(u)-{0}
        b=op(B);c=op(C)
        t=[{i:r for i in W if (r:=c[i].get(j,0))} for j in W]
        for i in W:
            for j in W:
                a={k*64+j:r for k,r in b[i].items()}
                add(a,{i*64+k:r for k,r in t[j].items()})
                if u:add(a,{i*64+j:u[0]})
                if a:put(p,a)
        if len(p)==4096:break
    if len(p)==4096:return None
    assert len(p)==4095,4096-len(p)
    v=next(null(p,4096))
    row=[{}for _ in W]
    for k,c in v.items():row[k//64][k%64]=c
    return row

def extend(A,B,C,r):
    # Build an arbitrary cyclic basis. Store the matrix for each new vector.
    piv={};L=[]
    def include(x,m):
        while x:
            k=max(x)
            if k not in piv:
                u=inv[x[k]]
                piv[k]=(scale(x,u),[scale(v,u)for v in m])
                L.append(k)
                return
            a=x[k];y,w=piv[k]
            add(x,y,a)
            for i in W:add(m[i],w[i],a)
    include({0:1},r)
    for k in L:
        x,h=piv[k]
        for l in I:
            y=combine(x,A[l])
            if not y:continue
            test=y.copy()
            while test and max(test) in piv:
                h0=max(test)
                add(test,piv[h0][0],test[h0])
            if not test:continue
            w=[combine(z,C[l])for z in h]
            for i in W:add(w[i],combine(B[l][i],h))
            include(y,w)
    assert len(L)==64,len(L)
    M=[]
    for j in W:
        x,h=piv[j]
        for i,a in x.items():
            if i<j:
                for t in W:add(h[t],M[i][t],a)
        M.append(h)
    return M

def build(tag):
    T,R,X,s,d=models('plus' if tag=='P' else 'minus')
    L=[[{} for _ in range(508)] for _ in range(508)]
    def pair(i,j,y):
        assert not L[i][j] and i!=j
        L[i][j]=L[j][i]=y
    for i,j in combinations(I,2):pair(i,j,T[0][i][j])
    A={};Y={}
    for a in weights:
        h=0
        H=twist(tag,a,T[0],s)
        G=invert(H)
        A[a]=action(H,R[h])
        Y[a]=[[scale(combine(x,G),d[h]) for x in row]for row in X[h]]
        for x in I:
            for u in W:
                pair(x,off[a]+u,{off[a]+k:t for k,t in A[a][x][u].items()})
        for i,j in combinations(W,2):pair(off[a]+i,off[a]+j,Y[a][i][j])
    M={}
    for a,b in combinations(weights,2):
        c=a^b
        r=hom(A[a],A[b],A[c])
        assert r is not None,(a,b,c)
        m=extend(A[a],A[b],A[c],r)
        M[a,b]=m;M[b,a]=[list(row)for row in zip(*m)]
        print(a,b,'hom ok',flush=True)
    def ratio(a,b):
        for i,j in combinations(W,2):
            x=Y[a][i][j]
            if not x:continue
            for k in W:
                v=combine(x,[m[k]for m in A[b]])
                if not v:continue
                w=combine(M[a,b][j][k],M[a,a^b][i])
                add(w,combine(M[a,b][i][k],M[a,a^b][j]))
                t=next(iter(v))
                u=mul[v[t]][inv[w[t]]]
                assert u and scale(w,u)==v
                return u
        raise AssertionError
    for a,b in combinations(weights,2):
        c=a^b
        r=mul[ratio(a,b)][ratio(b,a)]
        t=sqrt[mul[r][inv[ratio(c,a)]]]
        for i in W:
            for j in W:
                pair(off[a]+i,off[b]+j,{off[c]+k:mul[v][t]for k,v in M[a,b][i][j].items()})
    return L

if __name__=='__main__':
    import sys
    for tag in sys.argv[1:] or ['D','P']:
        print('table',tag,flush=True)
        T=build(tag)
        export(T,'table279_'+tag+'.txt')
