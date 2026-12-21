"""Свидетельства абсолютной простоты."""
from verify import *
def orbit(v,A):
    B=[v]
    D={}
    add(D,v)
    for b in B:
        for a in A:
            y=combine(a,b)
            if add(D,y)[0]:B.append(y)
            if len(B)==len(A):return True
    return False

def check(A,seed):
    n=len(A)
    rng=random.Random(seed)
    tr=[[sum(1<<j for j,y in enumerate(row) if y>>k&1) for k in range(n)] for row in A]
    for run in range(60):
        U=[1<<i for i in range(n)]
        word=[]
        rank=n
        for step in range(3*n+15):
            best=rank; pick=None
            for j in range(5):
                i=rng.randrange(n)
                M=[combine(A[i],u) for u in U]
                r=len(basis(M))
                if r and (pick==None or r<best):
                    best=r
                    pick=(i,M)
            if pick is None:break
            i,U=pick
            rank=best
            word.append(i)
            if rank==1:
                b=next(x for x in U if x)
                a=sum(1<<j for j,u in enumerate(U) if u)
                assert orbit(b,A) and orbit(a,tr)
                return word
    raise ValueError(seed)

if __name__=="__main__":
    W={i:check(read(f'results/{i}.json')['ad'],i+1000) for i in range(60)}
    (ROOT/'rank-one.json').write_text(json.dumps(W,indent=1))
    print(len(W),'OK')
