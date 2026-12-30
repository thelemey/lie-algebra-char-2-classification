"""Intrinsic character spaces, Note 274. No stored elimination results."""
from negative124 import null,verify
from model124 import add, put, mul, combine, bracket, rank, combinations
def diag(T):
 n=range(124)
 h=[{7:6,8:7},{8:1},{9:1},{59:1}]
 B={0:[{i:1}for i in n]}
 for a,x in enumerate(h):
    temp={}
    for i,W in B.items():
        p={};q={}
        for w in W:
            y=bracket(T,x,w)
            assert bracket(T,x,y)==y
            put(q,y);add(y,w);put(p,y)
        temp[i]=list(p.values());temp[i+2**a]=list(q.values())
    B=temp
 C=[v for A in B.values()for v in A]
 weights=[i for i in B for v in B[i]]
 assert len(C)==124 and len(B[0])==4 and all(len(B[i])==8 for i in range(1,16))
 p={}
 for i,v in enumerate(C):assert put(p,{**v,-1-i:1})
 def red(v):
    while v and max(v)>=0:
        k=max(v);add(v,p[k],v[k])
    return {-1-i:c for i,c in v.items()}
 z=[[red(bracket(T,x,y))for y in C]for x in C]
 assert all(weights[k]==(weights[i]^weights[j]) for i,row in enumerate(z)for j,col in enumerate(row)for k in col)
 return z,weights,C
from auto272 import coords,models,dot
def obstruction(T,w,C,L):
    n=range(124)
    V=[[i for i in n if w[i]==h]for h in range(16)]
    p={}
    for i,j in combinations(n,2):
        targets=V[w[i]^w[j]]
        b={k:{} for k in targets}
        for l in n:
            if T[i][l] and T[j][l]:
                for k,c in bracket(T,T[i][l],T[j][l]).items():
                    b[k][-1-l]=c
        for k in targets:
            r={l*128+k:c for l,c in T[i][j].items()}
            for h in V[w[i]]:
                if k in T[h][j]: add(r,{i*128+h:T[h][j][k]})
            for h in V[w[j]]:
                if k in T[i][h]: add(r,{j*128+h:T[i][h][k]})
            r.update(b[k])
            if r:put(p,r)
    q=[{-1-i:next(j for j in range(8)if mul[j][j]==v)for i,v in row.items()}for h,row in p.items()if h<0]
    ls=[{i:dot(t,v) for i,v in enumerate(C)}for t in L]
    print('der',sum(len(l)**2 for l in V)-len(p)+len(q),'obstruction rank',len(q),'with L',rank(q+ls))
    return q,ls
def red(P,v):
    y={i:c for i,c in v.items()if c}
    while y and max(y)>=0:
        k=max(y)
        if k not in P:return None
        add(y,P[k],y[k])
    return {-1-i:c for i,c in y.items()}
def act(T,Q,L,isA):

    p={}
    for v in Q:put(p,v)
    H=list(null(p,len(T)))
    print('H',len(H))
    if isA:
        assert len(Q)==rank(Q+L)==11 and rank(L)==5
        R={}
        V=[]
        for y in L+Q:
            if put(R,y):V.append(y)
        Q=V
    p={}
    for i,x in enumerate(Q):assert put(p,{**x,-1-i:1})
    reps=[]
    for h in H:
        M=[combine(h,row)for row in T]
        r=[]
        for i,v in enumerate(Q):
            y=red(p,{j:dot(v,x) for j,x in enumerate(M)})
            assert y is not None
            if isA:
                if i<5: assert all(j<5 for j in y)
                else:r.append({k-5:c for k,c in y.items() if k>=5})
            else:r.append(y)
        reps.append(r)
    P={};gen=[]
    def new(m):
        return put(P,{(i,j):c for i,row in enumerate(m)for j,c in row.items()})
    for m in reps:
        if new(m):gen.append(m)
    print('generated Lie',len(gen))
    allm=gen.copy()
    for m in allm:
        for x in gen:
            y=[combine(row,x)for row in m]
            if new(y):allm.append(y)
    print('assoc',len(allm))
    if isA:
        assert len(allm)==36
        return H,None
    b=[{(i,j):c for i,row in enumerate(m)for j,c in row.items()} for m in allm]
    z={}
    for x in b:
        y={(j,i):c for (i,j),c in x.items()}
        put(z,{i:dot(y,r) for i,r in enumerate(b)})
    ker=[combine(y,b)for y in null(z,len(b))]
    print("trace",len(z),"kernel",len(ker))
    a={}
    for x in ker:
        for j in range(len(Q)):
            put(a,{i:c for (i,k),c in x.items()if k==j})
    soc=[combine(x,Q)for x in null(a,len(Q))]
    assert (len(gen),len(b),len(z),len(ker),len(soc))==(50,132,68,64,4)
    print("trace annihilator dimension",len(soc))
    return H,soc
def square(y,T,q):
    r={}
    for i,c in y.items():
        add(r,q[i],mul[c][c])
        for j,d in y.items():
            if j>i:add(r,T[i][j],mul[c][d])
    return r
def special(U,Q,K,C,L,T,QH):
    assert rank(L[:4]+K)==4 and rank(Q+K)==14 and rank(Q+L)==15
    p={}
    for v in K:put(p,v)
    ann=list(null(p,124))
    D=[bracket(U,h,y)for h in QH for y in ann]
    assert rank(D)==119 and all(not dot(v,x) for v in L for x in D)
    H=[combine(y,C)for y in QH]
    HH=[bracket(T,y,x)for y in H for x in H]
    assert rank(HH)==109 and rank(H+HH)==110 and all(59 not in x for x in HH)
    assert any(59 in x for x in H)
    q=verify(T)
    sq=[square(x,T,q) for x in H]
    assert rank(H+sq)==110
    for x,r in zip(H,sq):
        t=x.get(59,0)
        assert r.get(59,0)==mul[t][t]
    print('annihilator, derived, restricted quotient OK')
if __name__=='__main__':
    A,B=models('minus')[0]
    P=models('plus')[0][0]
    for i,T in enumerate((A,B,P)):
        print(('A','B','L0')[i])
        U,w,C=diag(T)
        Q,L=obstruction(U,w,C,coords(i) if i<2 else [{59:1,90:1,105:1,111:1}])
        QH,K=act(U,Q,L,i==0)
        if i==1:special(U,Q,K,C,L,T,QH)
        if i==2:assert rank(K+L)==4
