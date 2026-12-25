"""Notes 197-202. Construct and recognize labels of the residual list 153.

Input: values on a binary basis as byte vectors over GF(256), using
the same polynomial basis as check_semisimple126.py. Only s>=3.
Run: python3 -B semi_label.py 6
"""
from itertools import combinations
from functools import reduce
from operator import xor
from random import Random
import sys
from check_semisimple126 import M, sq, inv, sqrt, ext
from semi_classes import labels, blocks, category


def scale(c,v):
    return tuple(M[c][x] for x in v)


def add(u,v):
    return tuple(a^b for a,b in zip(u,v,strict=True))


def F(v):
    return tuple(map(sq,v))


def dot(v,w):
    return reduce(xor,(M[a][b] for a,b in zip(v,w,strict=True)),0)


def apply(B,v):
    return tuple(dot(row,v) for row in B)


def rref(rows,cut=None):
    rows = list(map(tuple,rows))
    if not rows:
        return [],[]
    pivots=[]
    for j in range(len(rows[0]) if cut is None else cut):
        k=len(pivots)
        i=next((i for i in range(k,len(rows)) if rows[i][j]),None)
        if i is None:
            continue
        rows[k],rows[i]=rows[i],rows[k]
        rows[k]=scale(inv[rows[k][j]],rows[k])
        for h,x in enumerate(rows):
            if k!=h and x[j]:
                rows[h]=add(x,scale(x[j],rows[k]))
        pivots.append(j)
    return rows[:len(pivots)],pivots


def span(rows):
    return rref(rows)[0]


def ann(rows,m):
    R,idx=rref(rows)
    out=[]
    for j in range(m):
        if j not in idx:
            v=[0]*m
            v[j]=1
            for i,k in enumerate(idx):
                v[k]=R[i][j]
            out.append(tuple(v))
    return out


def wedge(u,v):
    return [add(scale(a,v),scale(b,u)) for a,b in zip(u,v,strict=True)]


def plus(B,C):
    return [add(u,v) for u,v in zip(B,C,strict=True)]


def admissible(A):
    return all(ext(i,A)>1 for i in range(1,1<<len(A)))


def classify(A,w,t):
    """Read the flag and all rectangular ranks directly from the rows of 153."""
    m=len(A)
    if not (3<=m<=7 and len(w)==4 and all(len(v)==m for v in [*w,t])
            and all(type(a)==int and 0<=a<256 for v in [A,*w,t] for a in v)
            and admissible(A)):
        raise ValueError("Invalid dimensions, field element or A")
    lam=tuple(sqrt[x^sq(x)] for x in A)
    V=span([lam,t,*w])
    s=len(V)
    if s<3:
        raise ValueError("Use Note 185 for s<3")
    B=plus(wedge(lam,t),plus(wedge(*w[:2]),wedge(*w[2:])))
    N=list(map(F,V))
    C=[]
    growth=[]
    steps=[ann([],m)]
    mark=None
    last=0
    sizes=[]
    # Restrict annihilators of C_j (or C_{j-1}+kA) to V.
    def insert(space):
        nonlocal last
        H=ann(space,m)
        dim=len(space)+s-len(span(space+V))
        if dim>last:
            sizes.append(dim-last)
            steps.append(H)
            last=dim

    while len(C)<m:
        Cnext=span(N+list(map(F,C)))
        assert len(Cnext)>len(C)
        growth.append(len(Cnext)-len(C))
        if mark is None and len(span(Cnext+[A]))==len(Cnext):
            mark=len(growth)
            insert(C+[A])
        insert(Cnext)
        C=Cnext
    lengths=tuple(sorted(sum(h>j for h in growth) for j in range(s)))
    assert tuple(sizes)==blocks(lengths,mark)
    k=len(sizes)
    ranks=[[len(span([apply(P,apply(B,v)) for v in Q])) for Q in steps]
           for P in steps]
    pairs=[]
    for i in range(k):
        for j in range(i,k):
            c=ranks[i][j]-ranks[i+1][j]-ranks[i][j+1]+ranks[i+1][j+1]
            assert c>=0 and (i!=j or c%2==0)
            pairs += [(i,j)]*(c//2 if i==j else c)
    assert 2*len(pairs)==ranks[0][0]
    return "line",lengths,mark,tuple(pairs)


def frame(lengths,mark,rng):
    # Rows of a random q in the abstract coordinates of the chains.
    m=sum(lengths)
    q=[]
    ends=[]
    for ell in lengths:
        row=tuple(rng.randrange(256) for _ in range(m))
        for _ in range(ell):
            q.append(row)
            row=F(row)
        ends.append(len(q)-1)
    Q,_=rref([v+tuple(int(i==j) for j in range(m)) for i,v in enumerate(q)],m)
    if len(Q)<m:
        return None
    cols=list(zip(*(v[m:] for v in Q)))
    end=ends[lengths.index(mark)]
    A=reduce(add,cols[end-mark+1:end+1])
    if not admissible(A):
        return None
    return A,[cols[i] for i in ends]


def split_form(P):
    m=len(P)
    terms=[]
    for i,j in combinations(range(m),2):
        c=P[i][j]
        if c:
            u=P[i]
            v=scale(inv[c],P[j])
            P=plus(P,wedge(u,v))
            terms.extend((u,v))
    assert not any(map(any,P))
    return terms


def construct(label,seed=202,attempts=2000):
    """Return one valid A,w,t for a line label from semi_classes.labels."""
    tag,lengths,mark,pairs=label
    m=sum(lengths)
    if not (tag=="line" and 3<=m<=7 and label in labels(m+2)):
        raise ValueError("Expected a residual label for 5<=n<=9")
    rng=Random(seed)
    sizes=blocks(lengths,mark)
    zero=(0,)*m
    for _ in range(attempts):
        point=frame(lengths,mark,rng)
        if point is None:
            continue
        A,V=point
        lam=tuple(sqrt[x^sq(x)] for x in A)
        E=[iter(V[sum(sizes[:i]):sum(sizes[:i+1])]) for i in range(len(sizes))]
        B=[zero]*m
        for i,j in pairs:
            B=plus(B,wedge(next(E[i]),next(E[j])))
        t=scale(inv[lam[0]],B[0])
        terms=split_form(plus(B,wedge(lam,t)))
        if len(terms)>4:
            continue
        w=terms[:]
        if len(V)==6:
            terms.append(t)
        for v in V:
            z=add(v,scale(M[v[0]][inv[lam[0]]],lam))
            if len(span(terms+[z]))>len(terms):
                terms.append(z)
                w.extend([z,zero])
        if len(w)>4:
            continue
        w.extend([zero]*(4-len(w)))
        assert len(span([lam,t,*w]))==len(V)
        assert len(span([lam,*w]))==min(5,len(V))
        assert plus(wedge(lam,t),plus(wedge(*w[:2]),wedge(*w[2:])))==B
        return A,tuple(w),t
    raise RuntimeError("No suitable frame for this seed and attempt limit")


def examples(n,show=False):
    count=0
    for label in labels(n):
        if label[0]!="line":
            continue
        for seed in (202,197):
            A,w,t=construct(label,seed)
            assert classify(A,w,t)==label
            count+=1
        if show and category(label)=="s3-r2":
            print(label,"A =",A,"w =",w,"t =",t)
    return count


if __name__=="__main__":
    if len(sys.argv)>1:
        print("Verified:",examples(int(sys.argv[1]),True))
    else:
        for n in range(5,10):
            print("n, presentations verified:",n,examples(n),flush=True)
