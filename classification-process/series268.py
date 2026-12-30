"""Notes 268-269. Symbolic Jacobi and square tests for arbitrary additive subgroups.
Run python3 -B series268.py. Use --export for two 252-dimensional examples over F8.
This checks rational identities over F8(a,b,c), not a sample of parameter values.
"""
from functools import lru_cache
from pathlib import Path
from model124 import mul, inv, I, export, combinations, combine, add, put, sys
from negative124 import verify

W = range(64)
root = Path(__file__).parent

def base(name):
    neg = name == 'minus'
    path = root / ('negative124_0.txt' if neg else 'model124_0.txt')
    T = [[{} for j in range(124)] for i in range(124)]
    for line in path.read_text().splitlines():
        i,j,*v = map(int,line.split())
        assert 0<=i<j<124 and not T[i][j] and v and len(v)%2==0
        T[i][j] = T[j][i] = dict(zip(v[::2],v[1::2]))
    F = [row[:60] for row in T[:60]]
    R = [[{k-60:c for k,c in d.items()} for d in row[60:]] for row in T[:60]]
    X = [row[60:] for row in T[60:]]
    d = [-2]+[-1]*6+[0]*15+[1]*16+[2]*15+[3]*6
    e = [(-v if neg else v) for v in d]+[1]
    assert all(0<=k<64 for row in R for d in row for k in d)
    assert all(0<=k<60 for row in F+X for d in row for k in d)
    assert all(e[k]==e[i]+e[j] for i,j in combinations(I,2) for k in F[i][j])
    return T,F,R,X,e,(2 if neg else 1)

def mixed(name):
    B = [[{} for j in W] for i in W]
    for line in (root / ('mixed268_'+name+'.txt')).read_text().splitlines():
        i,j,k,p,q,r,u = map(int,line.split())
        assert i in W and j in W and k in W and k not in B[i][j]
        assert p+q+r==0 and 1<=u<8
        B[i][j][k]=(p,q,r,u)
    for i in W:
        for j in W:
            for k,(p,q,r,u) in B[i][j].items():
                assert B[j][i][k]==(q,p,r,u)
    return B

# A term consists of exponents of binary linear forms in order of bitmask,
# followed by its F8 coefficient. Two variables: a,b,a+b.
# Three variables: a,b,a+b,c,a+c,b+c,a+b+c.
def push(d,k,t):
    d.setdefault(k,[]).append(t)

@lru_cache(None)
def expand(powers):
    # Monomial exponents are tuples of nonnegative integers. Each set is the
    # support in F2 of a product of powers of linear forms.
    n = len(powers).bit_length()
    if not any(powers):
        return frozenset({(0,)*n})
    j = next(i for i,t in enumerate(powers) if t)
    v = list(powers)
    v[j] -= 1
    support = set()
    for mon in expand(tuple(v)):
        for i in range(n):
            if (j+1)>>i & 1:
                y = list(mon)
                y[i] += 1
                u = tuple(y)
                if u in support:
                    support.remove(u)
                else:
                    support.add(u)
    return frozenset(support)

@lru_cache(None)
def zero(terms):
    if not terms:
        return True
    if len(terms)==2 and all(t[-1] for t in terms):
        return terms[0]==terms[1]
    # Remove the common Laurent factor, including all denominators.
    mins = tuple(map(min,zip(*terms)))[:-1]
    poly = {}
    for t in terms:
        for k in expand(tuple(x-y for x,y in zip(t,mins))):
            poly[k] = poly.get(k,0)^t[-1]
    return not any(poly.values())

def check(d):
    for k,L in d.items():
        assert zero(tuple(sorted(L))), (k,L)

def cyclic(R):
    rows = [{0:1}]
    piv = {}
    put(piv,rows[0])
    for y in rows:
        for op in R:
            x = combine(y,op)
            if put(piv,x):
                rows.append(x)
    assert len(rows)==64

def equivariance(R,e,B):
    for x in I:
        for i in W:
            for j in W:
                w = {}
                for l,c in R[x][i].items():
                    for k,(p,q,r,u) in B[l][j].items():
                        push(w,k,(p+e[x],q,r,mul[c][u]))
                for l,c in R[x][j].items():
                    for k,(p,q,r,u) in B[i][l].items():
                        push(w,k,(p,q+e[x],r,mul[c][u]))
                for l,(p,q,r,u) in B[i][j].items():
                    for k,c in R[x][l].items():
                        push(w,k,(p,q,r+e[x],mul[c][u]))
                check(w)
    print("All 245760 equivariance tests OK")

def nested(w,B,i,j,k):
    # [i_a,[j_a,k_b]]
    for l,(p,q,r,u) in B[j][k].items():
        for h,(x,y,z,v) in B[i][l].items():
            push(w,h,(p+x,q+z,r+y,mul[u][v]))

def local(w,R,e,d,k,f):
    # [[i_a,j_a],k_b] or action of the square in the same 124-section
    for l,c in f.items():
        for h,v in R[l][k].items():
            push(w,h,(-e[l],e[l],0,mul[mul[d][c]][v]))

def repeat(R,X,e,d,B):
    for j in W:
        for k in W:
            w = {}
            nested(w,B,0,j,k)
            nested(w,B,j,0,k)
            local(w,R,e,d,k,X[0][j])
            check(w)

def dependent(X,e,B):
    for j in W:
        for k in W:
            w = {}
            for l,(p,q,r,u) in B[0][j].items():
                for h,v in X[k][l].items():
                    push(w,h,(p,q,r-e[h],mul[u][v]))
            for l,(p,q,r,u) in B[j][k].items():
                for h,v in X[0][l].items():
                    push(w,h,(r-e[h],p,q,mul[u][v]))
            for l,(p,q,r,u) in B[k][0].items():
                for h,v in X[j][l].items():
                    push(w,h,(q,r-e[h],p,mul[u][v]))
            check(w)

def independent(B):
    for j in W:
        for k in W:
            w = {}
            for i1,i2,i3,a,b,c in [(0,j,k,1,2,4),(j,k,0,2,4,1),(k,0,j,4,1,2)]:
                for l,(p,q,r,u) in B[i1][i2].items():
                    for h,(x,y,z,v) in B[l][i3].items():
                        powers = [0]*7
                        powers[a-1],powers[b-1],powers[c-1]=p,q,y
                        powers[(a^b)-1],powers[6]=r+x,z
                        push(w,h,tuple(powers)+(mul[u][v],))
            check(w)
    print("All three types of external Jacobi identity OK")

def squares(R,e,d,B,sq):
    # Compare ad(w_{a,i})^2 with its representative in F on every W_b.
    # The residual is scalar g_i*((b/a)^2+b/a).
    g = {}
    for i in W:
        for k in W:
            w = {}
            nested(w,B,i,i,k)
            local(w,R,e,d,k,sq[60+i])
            if not k:
                z = [c for c in range(8) if zero(tuple(w.get(0,[])+[(-2,2,0,c),(-1,1,0,c)]))]
                assert len(z)==1
                if z[0]:
                    g[i]=z[0]
            if i in g:
                push(w,k,(-2,2,0,g[i]))
                push(w,k,(-1,1,0,g[i]))
            check(w)
    print("Square discrepancies",g)
    assert g==({60:4} if d==2 else {30:1,45:1,51:1})

def power(a,n):
    assert a
    r = 1
    for i in range(n%7):
        r=mul[r][a]
    return r

def example(name,charges=(1,2,3)):
    _,F,R,X,e,d = base(name)
    B = mixed(name)
    offset = {v:60+64*i for i,v in enumerate(charges)}
    N = 60+64*len(charges)
    T = [[{} for _ in range(N)] for _ in range(N)]
    def setpair(i,j,v):
        T[i][j]=T[j][i]=v
    for i,j in combinations(I,2):
        setpair(i,j,F[i][j])
    for a,o in offset.items():
        for x in I:
            for i in W:
                setpair(x,o+i,{o+k:mul[power(a,e[x])][u] for k,u in R[x][i].items()})
        for i,j in combinations(W,2):
            setpair(o+i,o+j,{k:mul[mul[d][power(a,-e[k])]][u] for k,u in X[i][j].items()})
        for b,t in offset.items():
            if b<=a:
                continue
            for i in W:
                for j in W:
                    y={}
                    for k,(p,q,r,u) in B[i][j].items():
                        y[offset[a^b]+k] = mul[mul[power(a,p)][power(b,q)]][mul[power(a^b,r)][u]]
                    setpair(o+i,t+j,y)
    return T

def numerical(name):
    T=example(name)
    count=0
    for i,j,k in combinations(range(len(T)),3):
        v=combine(T[i][j],T[k])
        add(v,combine(T[j][k],T[i]))
        add(v,combine(T[k][i],T[j]))
        assert not v,(i,j,k,v)
        count+=1
    assert count==2635500
    export(T,'series268_'+name+'_252.txt')
    print("Exported",name,"after checking",count,"Jacobi triples")

if __name__=="__main__":
    for name in ('minus','plus'):
        print(name)
        T,F,R,X,e,d=base(name)
        sq=verify(T)
        B=mixed(name)
        cyclic(R)
        equivariance(R,e,B)
        repeat(R,X,e,d,B)
        dependent(X,e,B)
        independent(B)
        squares(R,e,d,B,sq)
        if '--export' in sys.argv:
            numerical(name)
