"""The graded algebra of note 217 with n=4 and lambda(P) = F8."""
from itertools import combinations
from graded59 import Eight, pairs, b, action

basis=([('t',i,0) for i in range(4)]+
       [(w,j,0) for w in ('x','s') for j in range(1,8)]+
       [('y',j,p) for j in range(1,8) for p in pairs]+
       [(w,a,i) for w in ('v','m') for a in range(8) for i in range(4)])
index={a:i for i,a in enumerate(basis)}
degree=[dict(t=0,x=-2,s=2,y=0,v=-1,m=1)[a] for a,_,_ in basis]
weight=[0 if a=='t' else i+(8 if a in 'vm' else 0) for a,i,_ in basis]

class Table:
    def __init__(self,field=Eight):
        self.F=field
        F=field
        self.L=[F.zero,1,2,3,4,5,6,7]
        self.ad=[[{} for _ in basis] for _ in basis]
        for i,j in combinations(range(len(basis)),2):
            self.ad[i][j]=self.ad[j][i]=self.br(i,j)

    def put(self,out,i,v):
        F=self.F
        v=F.add(v,out.get(i,F.zero))
        if v==F.zero: out.pop(i,None)
        else: out[i]=v

    def br(self,i,j):
        F=self.F
        u,L=F.one,self.L
        A,a,p=basis[i]
        B,d,q=basis[j]
        h=a^d
        out={}
        def add(w,e=0,r=0,val=u):
            self.put(out,index[w,e,r],val)
        def identity(j,v=u):
            if j:
                add('y',j,(0,1),v)
                add('y',j,(2,3),v)
            else:
                add('t',3,0,v)
        def wedge(j,c,e,v=u):
            if c==e: return
            if j: add('y',j,tuple(sorted((c,e))),v)
            else:
                # The sum for equal weights is a scalar matrix.
                # Project to its (0,0) coefficient.
                if {c,e}=={0,1}: identity(0,v)
        if A=='t':
            if weight[j]>>a&1: self.put(out,j,u)
        elif A in 'xs' and B in 'xs':
            if A!=B: identity(h)
        elif A in 'xs' and B=='y':
            if h and b(*q):
                add(A,h,0,F.mul(L[h],F.inv(L[d])))
        elif A in 'xs':
            if (A,B) in [('x','m'),('s','v')]:
                add('v' if B=='m' else 'm',h,q)
        elif A=='y' and B=='y':
            for c,e in (q,q[::-1]):
                r=action(p,c)
                if r is not None: wedge(h,r,e)
            if b(*p): wedge(h,*q,F.mul(L[d],F.inv(L[a])))
            if b(*q): wedge(h,*p,F.mul(L[a],F.inv(L[d])))
        elif A=='y':
            r=action(p,q)
            if r is not None: add(B,h,r)
            if b(*p): add(B,h,q,F.mul(L[h if B=='v' else d],F.inv(L[a])))
        elif A==B:
            if h and b(p,q): add('s' if A=='m' else 'x',h,0,L[h])
        elif h:
            wedge(h,p,q,L[h])
            if b(p,q): identity(h,L[a])
        elif b(p,q):
            add('t',0)
            add('t',1,0,2);add('t',2,0,4)
            identity(0,L[a])
        return out

    def jacobi(self,i,j,k):
        out={}
        for a,c,e in ((i,j,k),(j,k,i),(k,i,j)):
            for r,f in self.ad[a][c].items():
                for v,g in self.ad[r][e].items():
                    self.put(out,v,self.F.mul(f,g))
        return out

    def check(self):
        for i,j in combinations(range(124),2):
            for r in self.ad[i][j]:
                assert weight[i]^weight[j]==weight[r]
                assert degree[i]+degree[j]==degree[r]
        n=0
        for i,j,k in combinations(range(124),3):
            res=self.jacobi(i,j,k)
            assert not res, (basis[i],basis[j],basis[k],res)
            n+=1
        print("Weights, degrees and",n,"Jacobi triples verified")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print(len(basis))
    Table(Eight).check()
