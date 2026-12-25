"""A simple Lie algebra of dimension 59 over F8. See note 212."""
from itertools import combinations
from functools import reduce
from operator import xor
from pathlib import Path
from graded59 import Table, Eight, basis, index, weight, degree

mul=[[Eight.mul(i,j) for j in range(8)] for i in range(8)]
inv=[0]+[Eight.inv(i) for i in range(1,8)]
assert all(mul[x][inv[x]]==1 for x in range(1,8))

def addto(row,v,c=1):
    for i,f in v.items():
        d=row.get(i,0)^mul[c][f]
        if d:
            row[i]=d
        else:
            row.pop(i,None)

class Rows:
    """Sparse elimination with highest column as pivot."""
    def __init__(self):
        self.pivots={}

    def insert(self,row):
        r={i:c for i,c in row.items() if c}
        while r:
            j=max(r)
            if j not in self.pivots:
                self.pivots[j]={i:mul[inv[r[j]]][c] for i,c in r.items()}
                return True
            addto(r,self.pivots[j],r[j])
        return False

    def __len__(self):
        return len(self.pivots)

def rank(rows):
    a=Rows()
    for r in rows:
        a.insert(r)
    return len(a)

def build():
    tab=Table(Eight)
    seen=set()
    for line in Path(__file__).with_name('correction59.txt').read_text().splitlines():
        i,j,k,c=map(int,line.split())
        assert 3<=i<j<59 and 0<=k<59 and 1<=c<=7
        assert (i,j,k) not in seen
        assert degree[k]==degree[i]+degree[j]+2 and weight[k]==weight[i]^weight[j]
        seen.add((i,j,k))
        r=tab.ad[i][j].copy()
        addto(r,{k:c})
        tab.ad[i][j]=tab.ad[j][i]=r
    assert len(seen)==281
    return tab

def bracket(tab,u,v):
    out={}
    for i,x in u.items():
        for j,y in v.items():
            addto(out,tab.ad[i][j],mul[x][y])
    return out

def evaluate(w,t):
    return reduce(xor,(t.get(i,0) for i in range(3) if w>>i&1),0)

def scalar(c,v):
    return {i:mul[c][d] for i,d in v.items()} if c else {}

def verify(tab):
    units=[{i:1} for i in range(59)]
    for i in range(59):
        assert not tab.ad[i][i]
        for j in range(59):
            assert tab.ad[i][j]==tab.ad[j][i]
            assert all(weight[k]==weight[i]^weight[j] for k in tab.ad[i][j])
    n=0
    for i,j,k in combinations(range(59),3):
        assert not tab.jacobi(i,j,k)
        n+=1
    assert rank(tab.ad[i][j] for i,j in combinations(range(59),2))==59
    print(n,"Jacobi triples, derived dimension 59")
    squares=[]
    for i,u in enumerate(units):
        sq=[bracket(tab,u,tab.ad[i][j]) for j in range(59)]
        tor={p:sq[weight.index(1<<p)].get(weight.index(1<<p),0)
             for p in range(3)}
        for j,v in enumerate(units):
            assert sq[j]==scalar(evaluate(weight[j],tor),v)
        squares.append({p:d for p,d in tor.items() if d})
    print("All 59 adjoint squares are toral combinations")
    assert [squares[i] for i in range(3)]==units[:3]

    # The special torus. These ranks are also used in note 213.
    for a in range(1,8):
        cols=[i for i in range(59) if weight[i]==a]
        assert len(cols)==8
        assert rank(tab.ad[i][j] for i,j in combinations(cols,2))==2
        if a>=4:
            assert rank(tab.ad[i][j] for i,j in combinations(cols,2)
                        if degree[i]==degree[j]==-1)==1
            r=rank({j:evaluate(1,tab.ad[i][j])^mul[inv[2]][evaluate(2,tab.ad[i][j])]
                    for j in cols} for i in cols)
            assert r==4
    print("Special torus: seven bracket images of dimension 2, four singular forms of rank 4")

    # New toroidal basis and images of the 56 old weight vectors.
    x={index['v',0,0]:1,index['v',0,1]:2}
    assert [squares[i] for i in x]==[{},{}]
    assert bracket(tab,units[27],units[28])=={1:1}
    tor=[units[0],units[1],{2:1,1:4,27:1,28:2}]
    assert x=={27:1,28:2}
    for y in tor:
        for v in units:
            br=bracket(tab,y,v)
            assert bracket(tab,y,br)==br
        for z in tor:
            assert not bracket(tab,y,z)
    images={a:[] for a in range(1,8)}
    for i in range(3,59):
        a=weight[i]
        v=bracket(tab,x,units[i])
        addto(v,units[i],1^(4 if a&2 else 0))
        for p,y in enumerate(tor):
            assert bracket(tab,y,v)==(v if a>>p&1 else {})
        images[a].append(v)
    assert rank(tor+[v for xs in images.values() for v in xs])==59
    def coords(y):
        row=y.copy()
        out={}
        for i in [2,0,1]:
            if i in row:
                out[i]=row[i]
                addto(row,tor[i],row[i])
        assert not row
        return out
    count=0
    for a,vecs in images.items():
        inner=[[coords(bracket(tab,v,w)) for w in vecs] for v in vecs]
        assert rank(c for row in inner for c in row)==2
        for j in range(1,8):
            if a!=j:
                assert rank({p:evaluate(j,c) for p,c in enumerate(row)}
                            for row in inner)==8
                count+=1
    print("New torus: 59 basis vectors,",count,"forms of rank 8")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    verify(build())
