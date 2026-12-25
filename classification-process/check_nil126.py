"""Independent coefficient checks for the nilpotent model of dimension 126."""
from itertools import combinations, product
from check_nil_three_space import canonical, mixed, W, S, U, total, bits, mv
from check_semisimple126 import br, dual, graded_derivations

def idx(a,m):
    return 14+16*(a-1)+m


def build():
    n=126
    out=[[0]*n for _ in range(n)]
    for i,j in product(S,repeat=2):
        out[i][j]=sum(1<<s for s in br[i][j])
    for a in U:
        X=canonical(a)
        for i,j in product(S,W):
            for m in bits(X[i][j]):
                out[i][idx(a,j)] ^= 1<<idx(a,m)
                out[idx(a,j)][i] ^= 1<<idx(a,m)
                out[idx(a,j)][idx(a,15-m)] ^= 1<<dual[i]
    for a,b in combinations(U,2):
        c=a^b
        if c<b:
            continue
        for i,j,k in mixed(a,b)[0]:
            x,y,z=idx(a,i),idx(b,j),idx(c,k)
            for s,t,r in [(x,y,z),(y,z,x),(z,x,y)]:
                out[s][t]^=1<<(14+((r-14)^15))
                out[t][s]^=1<<(14+((r-14)^15))
    return out


def squares(T):
    n=len(T)
    pi=[[int(i>=14 and (1+(i-14)//16)&b!=0)<<i for i in range(n)] for b in [1,2,4]]
    def pack(row):return sum(c<<(i*n) for i,c in enumerate(row))
    basis={}
    def reduce_row(v,c=0):
        while v:
            i=v.bit_length()-1
            if i not in basis:break
            x,y=basis[i]
            v^=x;c^=y
        return v,c
    for i,line in enumerate(T+pi):
        v,c=reduce_row(pack(line),1<<i)
        assert v
        basis[v.bit_length()-1]=v,c
    result=[]
    for line in T:
        v,c=reduce_row(pack([mv(line,w) for w in line]))
        assert not v
        result.append(c)
    return result


def check_jacobi(T):
    n = range(len(T))
    assert all(not T[i][i] for i in n)
    assert all(T[i][j]==T[j][i] for i,j in combinations(n,2))
    count=0
    for i,j,k in combinations(n,3):
        assert not mv(T[i],T[j][k])^mv(T[j],T[k][i])^mv(T[k],T[i][j])
        count+=1
    assert count==325500
    print("Alternating and Jacobi:",count,"triples verified.")


def check_switch(T, sqs):
    # The first 126 bits encode L and the last three the diagonal.
    def bracket(v,w):
        return total(mv(T[i],w) for i in bits(v))

    def square(v):
        return mv(sqs,v)^total(T[i][j] for i,j in combinations(bits(v),2))

    x=1<<idx(1,10)
    assert square(x)==2<<126
    coeffs=[]
    for s in (1,2,4):
        def dual_vector(values):
            return total(1<<dual[j] for j in S if (values[j]>>126)&s)
        v=dual_vector(sqs)
        p=dual_vector([square(mv(T[j],x)) for j in S])
        coeffs.append((v,p))
    assert coeffs==[(1<<5,1<<0),(1<<12,1<<9),(1<<10,1<<6)]
    for h in U:
        v=total(coeffs[i][0] for i in bits(h))
        p=total(coeffs[i][1] for i in bits(h))
        y=bracket(x,v)
        z=bracket(x,p)
        # Entire polynomial in the switching variable, projected on S.
        poly=[square(v),bracket(v,p),square(p)^square(y),bracket(y,z),square(z)]
        assert all(not (q & ((1<<14)-1)) for q in poly)
    print("Switch: pure second diagonal square, three character pairs, all polarizations.")


def run():
    T=build()
    check_jacobi(T)
    sqs=squares(T)
    assert all(not (q & (((1<<126)-1)^((1<<14)-1))) for q in sqs)
    check_switch(T,sqs)
    as_dicts=[[{k:1 for k in bits(x)} for x in line] for line in T]
    unknown,rank,dim0=graded_derivations(as_dicts)
    assert (unknown,rank,dim0)==(1988,1964,24)
    print("Derivations: rank",rank,"dim Der_0 =",dim0,"dim Der =",112+dim0)


if __name__=="__main__":
    run()
