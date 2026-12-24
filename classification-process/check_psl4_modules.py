#!/usr/bin/env python3
"""Notes 93-95. Exact composition factors of reduced highest weight modules in characteristic two."""
from functools import lru_cache, reduce
from itertools import combinations, product
from operator import xor
from random import Random
if not __debug__:
    raise RuntimeError("Run without -O")

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def add(seq):
    return reduce(xor,seq,0)

def mv(m,v):
    return add(m[i] for i in bits(v))

def trans(m):
    t=[0]*len(m)
    for i,c in enumerate(m):
        for j in bits(c):
            t[j]|=1<<i
    return tuple(t)

def mm(a,b):
    return tuple(mv(a,x) for x in b)

def plus(a,b):
    return tuple(x^y for x,y in zip(a,b))

def ident(n):
    return tuple(1<<i for i in range(n))

def insert(p,x,y=0):
    while x:
        i=x.bit_length()-1
        if i not in p:
            p[i]=(x,y)
            return True,y
        a,b=p[i]
        x^=a
        y^=b
    return False,y

def kernel(cols):
    p={}
    sol=[]
    for i,x in enumerate(cols):
        ok,y=insert(p,x,1<<i)
        if not ok:sol.append(y)
    return sol

def spin(mats,v):
    p={}
    q=[v]
    insert(p,v)
    for x in q:
        for a in mats:
            y=mv(a,x)
            if insert(p,y)[0]:
                q.append(y)
                if len(q)==len(a):return q
    return q

def split(mats,base):
    n=len(mats[0]); k=len(base)
    p={}
    for i,z in enumerate(base):
        assert insert(p,z,1<<i)[0]
    for e in ident(n):
        if insert(p,e,1<<len(base))[0]:base.append(e)
    a=[];b=[]
    for m in mats:
        col=[insert(p,mv(m,v))[1] for v in base]
        assert all(t>>k==0 for t in col[:k])
        a.append(tuple(col[:k]));b.append(tuple(t>>k for t in col[k:]))
    return a,b

def factors(mats):
    n=len(mats[0])
    if n==1:yield mats;return
    dual=list(map(trans,mats))
    rng=Random(n)
    def probes():
        yield from mats
        for _ in range(120):
            a=ident(n)
            for _ in range(5):
                x=rng.getrandbits(len(mats))
                b=tuple(mv(z,x) for z in zip(*mats))
                a=plus(mm(a,b),ident(n))
            yield a
    for m in probes():
        k=kernel(m)
        if not 1<=len(k)<=9:continue
        for dt,ops,ker in ((0,mats,k),(1,dual,kernel(trans(m)))):
            for v in ker:
                q=spin(ops,v)
                if len(q)<n:
                    if dt:q=kernel(tuple(sum(((t>>j)&1)<<i for i,t in enumerate(q)) for j in range(n)))
                    for part in split(mats,q):
                        yield from factors(part)
                    return
        if len(k)==1:
            yield mats
            return
    raise RuntimeError(n)

# Order: six negative, six positive, h1,h2,z.
lo=[(1,0),(2,1),(3,2),(2,0),(3,1),(3,0)]
off=lo+[(j,i) for i,j in lo]
H=[3,6,15]
def comm(a,b):
    if b>=12:
        if a>=12:return 0
        i,j=off[a]
        return (((H[b-12]>>i)^(H[b-12]>>j))&1)<<a
    if a>=12:return comm(b,a)
    i,j=off[a];s,t=off[b]
    if j==s and i==t:
        h=(1<<i)|(1<<j)
        return next(v<<12 for v in range(8) if mv(H,v)==h)
    if j==s:return 1<<off.index((i,t))
    if i==t:return 1<<off.index((s,j))
    return 0
br=[[comm(a,b) for b in range(15)] for a in range(15)]

def verma(sq,w):
    @lru_cache(None)
    def act(a,v):
        if not v:return (1<<(1<<a)) if a<6 else 0 if a<12 else w[a-12]
        b=(v&-v).bit_length()-1
        r=v^(1<<b)
        if a==b:return ((sq>>a)&1)<<r
        if a<b:return 1<<(v|(1<<a))
        return add(act(t,r) for t in bits(br[a][b]))^add(act(b,t) for t in bits(act(a,r)))
    return [tuple(act(a,v) for v in range(64)) for a in range(15)]

def validate(mats,sq,w):
    n=len(mats[0])
    for i,a in enumerate(mats):
        assert mm(a,a)==(a if i>=12 else ident(n) if sq>>i&1 else (0,)*n),(i,'square')
        for j,b in enumerate(mats[:i]):
            c=tuple(mv(u,br[i][j]) for u in zip(*mats))
            assert plus(mm(a,b),mm(b,a))==c,(i,j,'bracket')


def hom_dim(m,n):
    r=len(m[0]);p={}
    for x,y in zip(m,n):
        yt=trans(y)
        for i,j in product(range(r),repeat=2):
            insert(p,add(1<<(i*r+t) for t in bits(x[j]))^add(1<<(t*r+j) for t in bits(yt[i])))
    return r*r-len(p)

def candidate(sq,z=0):
    return next(m for m in factors(verma(sq,(0,0,z))) if len(m[0])==(8 if z else 16))

def check():
    for z in [0,1]:
        for sq in [0,1,3,5,7]:
            target=8 if z else 16
            match=[]
            for a,b in product([0,1],repeat=2):
                m=verma(sq,(a,b,z))
                validate(m,sq,(a,b,z))
                ff=list(factors(m))
                dims=sorted(len(s[0]) for s in ff)
                assert sum(dims)==64
                for s in ff:
                    if len(s[0])==target:
                        match.append(s)
                print("z",z,"mask",sq,"weight",a,b,dims)
            if match:
                print("intertwiners",sq,z,[hom_dim(m,match[0]) for m in match])
                assert all(hom_dim(m,match[0])==1 for m in match)
            assert bool(match)==(sq==1 or (not z and sq==5))

if __name__=='__main__':
    check()
