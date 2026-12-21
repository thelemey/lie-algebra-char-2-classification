"""Смена торической градуировки для PO и проверка отображения на P1(6)."""
from verify import *
def thin(t):
    return [[v<<((x^y)-1) if v else 0 for y,v in enumerate(R,1)] for x,R in enumerate(t,1)]

def iso(A,B,M):
    assert len(M)==len(A)==len(basis(M))==len(B)
    for i,x in enumerate(M):
        for j,y in enumerate(M):
            assert combine(M,A[i][j])==reduce(xor,(combine(B[h],y) for h in bits(x)),0)

def perm(A,B):
    a=[sum(map(bool,r)) for r in A];b=[sum(map(bool,r)) for r in B]
    if sorted(a)!=sorted(b):return
    def dfs(M):
        if len(M)==32:return M[1:]
        for x in range(1,32):
            if x in M:continue
            R=M+[x^i for i in M];k=len(M)
            if any(a[u-1]!=b[R[u]-1] for u in range(k,2*k)):continue
            if any(bool(A[u-1][v-1])!=bool(B[R[u]-1][R[v]-1]) for u in range(k,2*k) for v in range(1,u)):continue
            y=dfs(R)
            if y:return y
    return dfs([0])

def switch(A,v):
    D=A[v-1]
    if any(combine(D,j) for j in D):return
    R=[(1<<j)^a for j,a in enumerate(D)]
    B=[r[:] for r in A]
    for i,x in enumerate(D):
        if not x:continue
        for j,y in enumerate(D):
            if y:B[i][j]^=A[x.bit_length()-1][y.bit_length()-1]
    return B,R

def find(A,B):
    stack=[(A,[1<<i for i in range(31)],[])]
    visited=set()
    for a,M,path in stack:
        tag=tuple(sorted(sum(map(bool,r)) for r in a))
        if tag in visited:continue
        visited.add(tag)
        p=perm(a,B)
        if p:
            N=[None]*31
            for i,j in enumerate(p):N[j-1]=M[i]
            return N
        if len(path)>5:continue
        for v in range(1,32):
            z=switch(a,v)
            if z:
                b,U=z
                stack.append((b,[combine(M,y) for y in U],path+[v]))

def check():
    labels=[sum(1<<i for i in S) for t in (1,2,3) for S in combinations(range(6),t) if t!=3 or 5 not in S]
    labels=[x if x<32 else x^63 for x in labels]
    R=[1<<labels.index(j) for j in range(1,32)]
    P=KKP(1)
    A=[[combine([1<<(t-1) for t in labels],P[i.bit_length()-1][j.bit_length()-1]) for j in R] for i in R]
    iso(A,P,R)
    B=thin(read('po.json'))
    M=find(A,B)
    assert M
    N=[combine(R,x) for x in M]
    iso(B,P,N)
    print('PO -> P1 verified',N)
    (ROOT/'isomorphism.json').write_text(json.dumps(N))
if __name__=='__main__':check()
