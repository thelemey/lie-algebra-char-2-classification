"""Note 271. Restriction and extension of ordinary cocycles in the mixed case.
Run alongside the data and programs for Notes 268 and 270.
"""
from twist270 import cyclic, combinations, I, W, mul, combine, zero, models, tables
from model124 import rank,put
from negative124 import null
def cohomology(T,R):
    cyclic(R)
    pairs=list(combinations(I,2))+[(i+60,j+60) for i,j in combinations(W,2)]
    index={v:l for l,v in enumerate(pairs)}
    piv={}
    a={}
    # Gauge fix: on the first independent brackets in F set the form to zero.
    for i,j in combinations(I,2):
        if put(a,T[i][j]):
            put(piv,{index[i,j]:1})
    assert len(a)==60
    def insert(i,j,k):
        q={}
        for x,y,z in [(i,j,k),(j,k,i),(k,i,j)]:
            for h,c in T[x][y].items():
                if h!=z:
                    t=index[min(h,z),max(h,z)]
                    q[t]=q.get(t,0)^c
        put(piv,q)
    for i,j,k in combinations(I,3):
        insert(i,j,k)
    assert 1770-len(piv)==19
    for i in I:
        for j,k in combinations(W,2):
            insert(i,60+j,60+k)
    forms=[]
    for v in null(piv,len(pairs)):
        f={pairs[l]:u for l,u in v.items() if l<1770}
        b={(pairs[l][0]-60,pairs[l][1]-60):u for l,u in v.items() if l>=1770}
        forms.append((f,b))
    assert rank(f for f,b in forms)==len(forms)
    return forms
def relation(columns):
    piv={}
    for i,vec in enumerate(columns):
        for j,c in vec.items():piv.setdefault(j,{})[i]=c
    A={}
    for v in piv.values():put(A,v)
    return list(null(A,len(columns)))
def components(forms,e):
    ans={}
    for m in range(-4,5):
        rem=[{(i,j):v for (i,j),v in f.items()if e[i]+e[j]!=m}for f,b in forms]
        ans[m]=[(combine(v,[f for f,b in forms]),combine(v,[b for f,b in forms]))for v in relation(rem)]
    return ans
def extension(B,d,forms,m):
    def value(t,i,j):
        return mul[d[t]][forms[t].get((min(i,j),max(i,j)),0)]
    # Only mixed dependent triples 0,1,1. The all-0 case is covered by 269.
    for j in W:
        for k in W:
            w=[]
            for l,p,q,r,u in B[0,1][0][j]:
                if (y:=value(1,l,k)):
                    w.append((p,q,r-m,mul[y][u]))
            for l,p,q,r,u in B[1,1][j][k]:
                if (y:=value(0,l,0)):
                    w.append((r-m,p,q,mul[y][u]))
            for l,p,q,r,u in B[1,0][k][0]:
                if (y:=value(1,l,j)):
                    w.append((q,r-m,p,mul[y][u]))
            assert zero(tuple(w)),(m,j,k,w)

def check_all(name,A,C):
    T,R,X,e,d=models(name)
    B=tables(name)
    a,c=components(A,e),components(C,e)
    assert (len(A),len(C))==((15,14) if name=='minus' else (14,14))
    for f,b in C:
        degrees={e[i]+e[j] for i,j in f}
        assert len(degrees)==1 or degrees==({-4,-3} if name=='minus' else {2,3})
    upper=len(relation([f for f,b in A]+[f for L in c.values()for f,b in L]))
    assert upper==10
    total=0
    for m in a:
        pairs=a[m]+c[m]
        rel=relation([f for f,b in pairs])
        print(name,m,len(a[m]),len(c[m]),len(rel))
        for v in rel:
            l={j:t for j,t in v.items()if j<len(a[m])}
            r={j:t for j,t in v.items()if j>=len(a[m])}
            assert combine(l,[f for f,b in pairs])==combine(r,[f for f,b in pairs])!={}
            forms=[combine(h,[b for f,b in pairs]) for h in (l,r)]
            extension(B,d,forms,m)
            total+=1
    assert total==upper
    print(name,'dim H2 =',total)

if __name__=="__main__":
    for name in ['minus','plus']:
        T,R,X,e,d=models(name)
        check_all(name,*(cohomology(T[i],R[i]) for i in [0,1]))
