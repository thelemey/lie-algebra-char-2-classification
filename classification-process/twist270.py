"""Note 270. Universal mixed brackets for two choices of module.
Run with series268.py and the four 124-dimensional tables, without -O.
Two or three independent variables in characteristic two. No interpolation used.
"""
from model124 import rank, export
from series268 import (base, mixed, W, I, root, push, check, zero, mul, inv,
                       local, cyclic, verify, combinations, combine, add, power, sys)

def models(name):
    T,F,R,X,e,d=base(name)
    neg=name=='minus'
    path=root/('negative124_1.txt' if neg else 'model124_1.txt')
    U=[[{} for _ in range(124)] for _ in range(124)]
    for line in path.read_text().splitlines():
        i,j,*v=map(int,line.split())
        assert 0<=i<j<124 and not U[i][j] and v and len(v)%2==0
        U[i][j]=U[j][i]=dict(zip(v[::2],v[1::2]))
    assert F==[r[:60] for r in U[:60]]
    Q=[[{k-60:c for k,c in v.items()} for v in row[60:]]for row in U[:60]]
    Y=[row[60:] for row in U[60:]]
    assert all(0<=k<64 for row in Q for v in row for k in v)
    assert all(0<=k<60 for row in Y for v in row for k in v)
    return (T,U),(R,Q),(X,Y),e,(d,7 if neg else 1)

def tables(name):
    # For B[t,s][i][j], entries are (output, exponent of a,b,a+b, coefficient).
    B={(t,s):[[[] for j in W]for i in W]for t in range(2) for s in range(2)}
    for i,row in enumerate(mixed(name)):
        for j,d in enumerate(row):
            for k,v in d.items():
                B[0,0][i][j].append((k,)+v)
    for line in (root/('twist270_'+name+'.txt')).read_text().splitlines():
        t,i,j,k,p,q,r,u=map(int,line.split())
        assert i in W and j in W and k in W and p+q+r==0 and 1<=u<8
        B[t,1][i][j].append((k,p,q,r,u))
        if not t:
            B[1,0][j][i].append((k,q,p,r,u))
    for (t,s),A in B.items():
        for i in W:
            for j in W:
                w={}
                for k,p,q,r,u in A[i][j]:
                    push(w,k,(p,q,r,u))
                for k,p,q,r,u in B[s,t][j][i]:
                    push(w,k,(q,p,r,u))
                check(w)
        k=A[0][next(j for j in W if A[0][j])][0][0]
        assert any(sum(l==k for l,*_ in col)==1 for col in A[0])
    return B

def equiv(R,e,B,t,s):
    A=B[t,s]
    for x in I:
        for i in W:
            for j in W:
                w={}
                for l,c in R[t][x][i].items():
                    for k,p,q,r,u in A[l][j]:
                        push(w,k,(p+e[x],q,r,mul[c][u]))
                for l,c in R[s][x][j].items():
                    for k,p,q,r,u in A[i][l]:
                        push(w,k,(p,q+e[x],r,mul[c][u]))
                for l,p,q,r,u in A[i][j]:
                    for k,c in R[t^s][x][l].items():
                        push(w,k,(p,q,r+e[x],mul[c][u]))
                check(w)
    print("equivariant",t,s)

def nested(w,B,t,s,i,j,k):
    for l,p,q,r,u in B[t,s][j][k]:
        for h,x,y,z,v in B[t,t^s][i][l]:
            push(w,h,(p+x,q+z,r+y,mul[u][v]))

def repeat(R,X,e,d,B,t,s):
    for j in W:
        for k in W:
            w={}
            nested(w,B,t,s,0,j,k)
            nested(w,B,t,s,j,0,k)
            local(w,R[s],e,d[t],k,X[t][0][j])
            check(w)

def dependent(X,e,d,B):
    # t=0,s=1 and t+s=1. All other orders follow by symmetry.
    for j in W:
        for k in W:
            w={}
            for l,p,q,r,u in B[0,1][0][j]:
                for h,v in X[1][k][l].items():
                    push(w,h,(p,q,r-e[h],mul[d[1]][mul[u][v]]))
            for l,p,q,r,u in B[1,1][j][k]:
                for h,v in X[0][0][l].items():
                    push(w,h,(r-e[h],p,q,mul[d[0]][mul[u][v]]))
            for l,p,q,r,u in B[1,0][k][0]:
                for h,v in X[1][j][l].items():
                    push(w,h,(q,r-e[h],p,mul[d[1]][mul[u][v]]))
            check(w)

def independent(B,t,s,h):
    for j in W:
        for k in W:
            w={}
            L=[(0,1,t),(j,2,s),(k,4,h)]
            for _ in range(3):
                (i1,a,u),(i2,b,v),(i3,c,f)=L
                for l,p,q,r,m in B[u,v][i1][i2]:
                    for y,x,z,g,jj in B[u^v,f][l][i3]:
                        powers=[0]*7
                        powers[a-1],powers[b-1],powers[c-1]=p,q,z
                        powers[(a^b)-1],powers[6]=r+x,g
                        push(w,y,tuple(powers)+(mul[m][jj],))
                L=L[1:]+L[:1]
            check(w)
    print("independent",t,s,h)

def squares(R,e,d,B,sq,t,s):
    g={}
    for i in W:
        for k in W:
            w={}
            nested(w,B,t,s,i,i,k)
            local(w,R[s],e,d[t],k,sq[t][60+i])
            if not k:
                z=[c for c in range(8) if zero(tuple(w.get(0,[])+[(-2,2,0,c),(-1,1,0,c)]))]
                assert len(z)==1,(i,w)
                if z[0]:
                    g[i]=z[0]
            if i in g:
                push(w,k,(-2,2,0,g[i]))
                push(w,k,(-1,1,0,g[i]))
            check(w)
    print("squares",t,s,g)
    return g

def example(name):
    T,R,X,e,d=models(name)
    B=tables(name)
    charges={1:0,2:1,3:1}
    offsets={a:60+64*(a-1) for a in charges}
    U=[[{}for _ in range(252)]for _ in range(252)]
    def setpair(i,j,v):
        U[i][j]=U[j][i]=v
    for i,j in combinations(I,2):
        setpair(i,j,T[0][i][j])
    for a,t in charges.items():
        o=offsets[a]
        for x in I:
            for i in W:
                setpair(x,o+i,{o+k:mul[power(a,e[x])][u] for k,u in R[t][x][i].items()})
        for i,j in combinations(W,2):
            setpair(o+i,o+j,{k:mul[mul[d[t]][power(a,-e[k])]][u]for k,u in X[t][i][j].items()})
        for b,s in charges.items():
            if b<=a:continue
            for i in W:
                for j in W:
                    y={}
                    for k,p,q,r,u in B[t,s][i][j]:
                        z=offsets[a^b]+k
                        y[z]=y.get(z,0)^mul[mul[power(a,p)][power(b,q)]][mul[power(a^b,r)][u]]
                    setpair(o+i,offsets[b]+j,{k:v for k,v in y.items()if v})
    return U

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
    export(T,'twist270_'+name+'_252.txt')
    print("Exported",name,"after checking",count,"Jacobi triples")

if __name__=="__main__":
    for name in ['minus','plus']:
        print(name)
        T,R,X,e,d=models(name)
        sq=[verify(V)for V in T]
        assert sq[0][:60]==sq[1][:60]
        for M in R:
            cyclic(M)
        assert rank(y for op in R[0] if not op[0] for y in op)==64
        for A in X:
            assert rank(y for row in A for y in row)==60
        B=tables(name)
        for t,s in [(0,1),(1,1)]:
            equiv(R,e,B,t,s)
        for t,s in [(0,1),(1,0),(1,1)]:
            repeat(R,X,e,d,B,t,s)
        dependent(X,e,d,B)
        print("repeated and dependent triples OK")
        for t,s,h in [(0,0,1),(0,1,1),(1,1,1)]:
            independent(B,t,s,h)
        for t,s in [(0,1),(1,0),(1,1)]:
            g=squares(R,e,d,B,sq,t,s)
            expected=([{60:4},{}] if name=='minus' else
                      [{30:1,45:1,51:1},{30:1,45:1,51:1,56:2}])
            assert g==expected[t]
        if '--export' in sys.argv:
            numerical(name)
