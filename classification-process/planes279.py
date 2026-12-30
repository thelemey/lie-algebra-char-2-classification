"""Direct checks of the canonical characters and the three extensions in each table."""
from run279 import read
from rank275 import diag
from tempfile import TemporaryDirectory
from pathlib import Path
from model124 import bracket,put,export,combine,add,rank,mul,inv,combinations
from twist270 import models
from auto272 import coords
from intrinsic274 import diag as split, obstruction, act
from glue279 import sqrt,off
import subprocess,sys

def flag():
    T=models("plus")[0][0]
    U,w,C=split(T)
    L=[{59:1,90:1,105:1,111:1},{3:1,122:1}]
    Q,K=obstruction(U,w,C,L)
    H,P=act(U,Q,K,False)
    assert rank(K+P)==4
    return L

def squares(S):
    p={}
    for i,op in enumerate(S[:60]):
        r={(j,k):c for j,col in enumerate(op) for k,c in col.items()}
        r[-1,i]=1
        assert put(p,r)
    q=[]
    for op in S:
        r={(j,k):c for j,col in enumerate(op) for k,c in combine(col,op).items()}
        for h in sorted(p,reverse=True):
            if h in r:add(r,p[h],r[h])
        assert all(j==-1 for j,k in r)
        q.append({k:c for (j,k),c in r.items()})
    return q

def planes(tag):
    T=read("table279_"+tag+".txt")
    S=models("plus" if tag=="P" else "minus")[0][0]
    P=flag() if tag=="P" else coords(0)
    q=squares(S)
    scale=1 if tag=="P" else inv[sqrt[2]]
    emb=[{i:(1 if i<60 else scale)}for i in range(124)]
    for i,j in combinations(range(124),2):
        assert bracket(T,emb[i],emb[j])==combine(S[i][j],emb)
    for a in (2,4,6):
        f={}
        v=sqrt[mul[a][a]^a]
        if tag=="P":
            add(f,P[0],v)
            add(f,P[1],a>>2)
        else:
            add(f,P[4],v)
            add(f,P[3],sqrt[mul[7][a>>1]])
            add(f,P[2],sqrt[mul[7][a>>2]])
        Y=range(off[a],off[a]+128)
        assert rank(T[i][j] for i,j in combinations(Y,2))==124
        assert all(k<124 for i,j in combinations(Y,2) for k in T[i][j])
        for i,x in enumerate(emb):
            y=combine(q[i],emb)
            for k in Y:
                g=combine(x,T[k])
                assert all(j in Y for j in g)
                z=bracket(T,x,g)
                add(z,combine(y,T[k]))
                assert z==({k:mul[f[i]][f[i]]} if i in f else {}),(a,i,k,z,f.get(i))
        print(tag,a,"character and bracket OK",flush=True)
        J=list(range(124))+list(Y)
        l={j:i for i,j in enumerate(J)}
        M=[[{l[k]:t for k,t in T[i][j].items()} for j in J]for i in J]
        A,w=diag(M)
        with TemporaryDirectory() as d:
            path=Path(d)/'graded.txt'
            export(A,path)
            result=subprocess.check_output(['./rank279small','rank'],input=(' '.join(map(str,w))+'\n').encode()+path.read_bytes()).decode().strip()
            print(result,flush=True)
            assert result.endswith('j 16' if tag=='D' else 'j 18')
if __name__=="__main__":
    for tag in sys.argv[1:] or ['D','P']:planes(tag)
