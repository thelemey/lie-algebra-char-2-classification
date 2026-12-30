"""Direct check of H^2 with trivial coefficients using only exported tables.
No assumptions on the dimensions of restriction images. Only ad(z)-weight zero.
"""
from pathlib import Path
from itertools import combinations, product
from model124 import rank,put

def test(path):
    R=range(252)
    F=range(60)
    V=[range(60+64*j,124+64*j) for j in range(3)]
    T=[[{}for _ in R]for _ in R]
    for row in Path(path).read_text().splitlines():
        i,j,*v=map(int,row.split())
        assert not T[i][j] and 0<=i<j<252 and len(v)%2==0
        T[i][j]=T[j][i]=dict(zip(v[::2],v[1::2]))
    for d,H in enumerate([F]+V):
        for i in H:assert T[59][i]==({i:d}if d else {})
    n=sum(len(H)*(len(H)-1)//2 for H in [F]+V)
    cb=rank(T[i][j]for H in [F]+V for i,j in combinations(H,2))
    assert n==7818 and cb==60
    piv={}
    def eq(i,j,k):
        r={}
        for x,y,z in [(i,j,k),(j,k,i),(k,i,j)]:
            for h,c in T[x][y].items():
                if h==z:continue
                a=min(h,z)*252+max(h,z)
                r[a]=r.get(a,0)^c
        put(piv,r)
    for i,j,k in combinations(F,3): eq(i,j,k)
    for H in V:
        for i in F:
            for j,k in combinations(H,2):eq(i,j,k)
    before=n-len(piv)-cb
    for i,j,k in product(*V):eq(i,j,k)
    print(path,n,cb,len(piv),before,n-len(piv)-cb,flush=True)
    return n-len(piv)-cb

if __name__=="__main__":
    for prefix,name,d in [('twist270','minus',10),('twist270','plus',10),
                          ('series268','minus',15),('series268','plus',13)]:
        assert test(prefix+'_'+name+'_252.txt')==d
