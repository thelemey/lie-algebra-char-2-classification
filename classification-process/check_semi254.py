"""Note 202. Build the four 254-dimensional tables with s=3, rank 2, epsilon=1.

Keep the standard S and PBW module bases of check_semisimple126.py.
Only the standard library and files from this directory are used.
"""
from itertools import combinations, product
from math import comb
from semi_classes import labels,category
from semi_label import construct,classify,span,F
from check_semisimple126 import (
    S,W,br,dual,module,tensor,ext,inv,sqrt,sq,mul,apply,add,axpy
)
from check_nil_partitions import jacobi

if not __debug__:
    raise RuntimeError("Run without -O")


def idx(a,i):
    return 14+16*(a-1)+i


def table(A,w,t):
    m=len(A)
    G=range(1,1<<m)
    n=14+16*len(G)
    T=[[{} for _ in range(n)] for _ in range(n)]
    U={a:1^ext(a,A) for a in G}
    d={a:sq(U[a])^U[a] for a in G}
    H={a:mul(ext(a,w[0]),ext(a,w[1]))^mul(ext(a,w[2]),ext(a,w[3])) for a in G}
    X={a:module(ext(a,A),tuple(ext(a,v) for v in w)) for a in G}
    for i,j in product(S,S):
        T[i][j]=br[i][j].copy()
    for a,i,s in product(G,W,S):
        for j,c in X[a][s][i].items():
            T[s][idx(a,i)][idx(a,j)]=c
            T[idx(a,i)][s][idx(a,j)]=c
            T[idx(a,i)][idx(a,15-j)][dual[s]]=c
    for a,b in combinations(G,2):
        c=a^b
        if c<b:
            continue
        den=sqrt[mul(U[a],U[b],U[c])]
        val=mul(sqrt[d[a]],ext(b,t))^mul(sqrt[d[b]],ext(a,t))
        for z in (a,b,c):
            val^=mul(den,H[z],inv[U[z]])
        seeds={}
        add(seeds,(15,15),val)
        for mask in (3,12):
            seeds[15,mask]=mul(d[a],inv[den])
            seeds[mask,15]=mul(d[b],inv[den])
        for j in range(4):
            seeds[15^(1<<j),15^(1<<(j^1))]=mul(U[a],U[b],inv[den])
        for (i,j,k),v in tensor(X[a],X[b],seeds).items():
            I,J,K=idx(a,i),idx(b,j),idx(c,k)
            for x,y,z in [(I,J,K),(J,K,I),(K,I,J)]:
                output=14+((z-14)^15)
                T[x][y][output]=T[y][x][output]=v
    return T


def recover(T):
    """Eliminate all inner degree-zero operators from the actual adjoint squares."""
    n=len(T)
    m=(n+2).bit_length()-5
    assert n==(1<<(m+4))-2
    pivots={}
    def pack(row):
        return {i*n+j:c for i,v in enumerate(row) for j,c in v.items()}
    def reduce_row(x):
        while x:
            p=min(x)
            if p not in pivots:
                break
            axpy(x,pivots[p],x[p])
        return x
    def insert(x):
        v=reduce_row(x)
        assert v and min(v)<n*n
        p=min(v)
        pivots[p]={k:mul(c,inv[v[p]]) for k,c in v.items()}
    for i in S:
        insert(pack(T[i]))
    for j in range(m):
        D={i*n+i:1 for i in range(14,n) if (1+(i-14)//16)>>j&1}
        insert(D|{n*n+j:1})
    squares=[]
    for row in T:
        r=reduce_row(pack([apply(row,v) for v in row]))
        assert all(n*n<=p<n*n+m for p in r)
        squares.append(tuple(r.get(n*n+j,0) for j in range(m)))
    N=span(squares)
    assert len(N)==len(span(squares[:14]))==3
    assert len(span(N+list(map(F,N))))==m
    return N


def read_params(T):
    """Read the rows from T in the marked basis, normalizing t at label 1."""
    m=(len(T)+2).bit_length()-5
    basis=[1<<i for i in range(m)]
    A=tuple(T[4][idx(a,0)][idx(a,0)] for a in basis)
    w=tuple(tuple(sqrt[apply(T[j],T[j][idx(a,0)]).get(idx(a,0),0)]
                  for a in basis) for j in range(4))
    t=[0]
    for b in basis[1:]:
        c=1^b
        den=sqrt[mul(1^A[0],1^ext(b,A),1^ext(c,A))]
        f=T[idx(1,15)][idx(b,15)].get(idx(c,15),0)
        for a in (1,b,c):
            h=mul(ext(a,w[0]),ext(a,w[1]))^mul(ext(a,w[2]),ext(a,w[3]))
            f^=mul(den,h,inv[1^ext(a,A)])
        t.append(mul(f,inv[sqrt[sq(A[0])^A[0]]]))
    return A,w,tuple(t)


def run():
    # First compare the generic construction with the old 126-dimensional code.
    import check_semisimple126 as src
    assert src.table(153)==table((2,4,8),((1,2,4),(7,5,6),(0,4,0),(0,0,1)),(17,33,71))
    u=(0,0,0)
    v=(17,33,71)
    z=(5,9,13)
    # Rows 7 and 10 of Note 186 and the two examples in Note 189.
    params=[read_params(src.table(153)), ((2,4,8),(v,u,u,u),z),
            ((2,4,8),(v,u,z,u),u), ((2,4,8),((2,4,8),v,u,u),u)]
    assert [classify(*data)[-1] for data in params]==[
        ((1,1),),((1,1),),(),((0,1),)]
    total=0
    for label in labels(6):
        if category(label)!="s3-r2":
            continue
        A,w,t=construct(label,197)
        assert classify(A,w,t)==label
        T=table(A,w,t)
        assert read_params(T)==(A,w,t)
        assert classify(*read_params(T))==label
        count=jacobi(T)
        assert count==comb(254,3)
        N=recover(T)
        assert N==span([tuple(x^sq(x) for x in A),F(t),*map(F,w)])
        mark=1 if len(span(N+[A]))==3 else 2
        assert mark==label[2]
        print(label,"Jacobi triples",count,"dim N",len(N),"mark",mark,flush=True)
        total+=count
    assert total==4*comb(254,3)
    print("Total:",total)


if __name__=="__main__":
    run()
