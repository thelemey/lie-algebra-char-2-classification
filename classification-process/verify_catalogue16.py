#!/usr/bin/env python3
"""Compute isomorphism invariants for the five dimension-16 tables and note 35."""
from itertools import combinations
from pathlib import Path
import json
import sys
import zipfile
from check_sixteen import table

if not __debug__:
    raise RuntimeError("Run without -O")

def bits(n):
    while n:
        t=n&-n
        yield t.bit_length()-1
        n^=t

def span(words):
    p={}
    for x in words:
        while x:
            h=x.bit_length()-1
            if h in p:x^=p[h]
            else:
                p[h]=x
                break
    return p

def rem(p,x):
    for h in sorted(p,reverse=True):
        if x>>h&1:x^=p[h]
    return x

def image(cols,x):
    out=0
    for i in bits(x):out^=cols[i]
    return out

def pack(cols):
    return sum(c<<(16*i) for i,c in enumerate(cols))

def compose(m,n):
    return [image(m,x) for x in n]

def catalogue(T):
    assert all(not T[i][i] and all(T[i][j]==T[j][i] for j in range(16)) for i in range(16))
    for i,j,k in combinations(range(16),3):
        assert image(T[i],T[j][k])^image(T[j],T[i][k])^image(T[k],T[i][j])==0
    # Absolute simplicity from the associative algebra of inner operators.
    words=list(T)
    piv=span(pack(r) for r in words)
    assert len(piv)==16
    for r in words:
        if len(piv)==256:break
        for d in T:
            m=compose(d,r)
            h=rem(piv,pack(m))
            if h:
                piv[h.bit_length()-1]=h
                words.append(m)
    assert len(piv)==256
    inner=span(pack(r) for r in T)
    def sq(x):return pack(compose(x,x))
    outer=[rem(inner,sq(x)) for x in T]
    assert len(set(outer))==2 and 0 in outer
    ell=sum(bool(x)<<i for i,x in enumerate(outer))
    # Solve all invariance equations for the alternating form.
    ids={(i,j):1<<t for t,(i,j) in enumerate(combinations(range(16),2))}
    def pair(x,j):
        return sum(ids[(min(i,j),max(i,j))] for i in bits(x) if i!=j)
    eqs=span(pair(T[i][j],k)^pair(T[i][k],j) for i in range(16) for j,k in combinations(range(16),2))
    assert len(eqs)==119
    values=0
    for i in range(120):
        if i not in eqs or (eqs[i]&values).bit_count()%2:values|=1<<i
    g=[sum(int(bool(pair(1<<j,i)&values))<<j for j in range(16)) for i in range(16)]
    assert len(span(g))==16
    u=next(x for x in range(1,65536) if image(g,x)==ell)
    def ad(x):
        return [image(r,x) for r in T]
    D=ad(u)
    d2=compose(D,D)
    assert d2==[0]*16 or d2==D
    W=list(span(D).values())
    derived=list(span(image(ad(x),y) for x,y in combinations(W,2)).values())
    adj=[pack(ad(x)) for x in W]
    closure=span(adj+[sq(ad(x)) for x in W])
    if d2==D:
        # Determine the cubic of the three spectral values on the Heisenberg quotient.
        C=list(span(x^(1<<i) for i,x in enumerate(D)).values())
        C1=list(span(image(ad(x),y) for x,y in combinations(C,2)).values())
        assert len(C)==8 and len(C1)==7
        t=next(x for x in C if (x&ell).bit_count()%2)
        Z=span([u])
        def relation(a,b):
            R=ad(t)
            for x in C1:
                if rem(Z,image(R,image(R,image(R,x)))^(image(R,x) if a else 0)^(x if b else 0)):
                    return False
            return True
        pairs=[(a,b) for a in range(2) for b in range(2) if relation(a,b)]
        assert len(pairs)==1
        return ('toral',pairs[0])
    return ('nil',len(W),len(derived),len(closure))

# GF(4) with w=2 and w^2=w+1.
times=[[0]*4,[0,1,2,3],[0,2,3,1],[0,3,1,2]]
def add(a):
    s=0
    for x in a:s^=x
    return s

def rank4(rows):
    piv={}
    for v in rows:
        v=list(v)
        while any(v):
            i=next(i for i,x in enumerate(v) if x)
            if i not in piv:
                piv[i]=[times[times[v[i]][v[i]]][c] for c in v]
                break
            v=[x^times[v[i]][y] for x,y in zip(v,piv[i])]
    return list(piv.values())

def model(A,B,P,Q):
    def val(poly):
        def term(m):
            c=1
            for z in [A,B,P,Q]:
                for _ in range(m%32):c=times[c][z]
                m//=32
            return c
        return add(term(x) for x in poly)
    T=[[[val(v.get(j,())) for j in range(16)] for v in row] for row in table()]
    def ad(x):
        return [[add(times[c][T[i][j][k]] for i,c in enumerate(x)) for k in range(16)] for j in range(16)]
    def apply(N,x):return [add(times[c][N[i][j]] for i,c in enumerate(x)) for j in range(16)]
    def flat(N):return sum(N,[])
    def sq(N):return flat([apply(N,x) for x in N])
    assert A in (0,1) and B in (0,1,2)
    a=A
    b=times[B][B]
    u=[P,0,Q,0,0,0,B^b,A^a,times[P*Q][a^b],times[Q][a^b^1],times[P][a^b^1],a^b,times[a^1][b],0,0,0]
    D=ad(u)
    assert not any(sq(D))
    I=rank4(D)
    I2=rank4(apply(ad(x),y) for x,y in combinations(I,2))
    closure=rank4([flat(ad(x)) for x in I]+[sq(ad(x)) for x in I])
    return ('nil',len(I),len(I2),len(closure))

if __name__=="__main__":
    expected={'II':('nil',6,5,6),'IV':('nil',6,5,7),'V':('nil',4,0,4),'VI':('nil',6,5,7),'VII':('nil',6,0,6)}
    targets={23:expected['II'],24:expected['IV'],25:expected['VII'],26:('toral',(0,1)),27:expected['V']}
    for key,args in [('II',(1,2,0,0)),('IV',(1,2,1,0)),('V',(1,1,1,0)),('VI',(0,0,1,1)),('VII',(1,1,1,1))]:
        value=model(*args)
        assert value==expected[key]
        print(key,value)
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'Сводка текущих результатов'/'Lie_char2_checks.zip'
    with zipfile.ZipFile(path) as archive:
        for i in range(23,28):
            value=catalogue(json.loads(archive.read('results/'+str(i)+'.json'))['ad'])
            assert value==targets[i]
            print('M'+str(i),value)
