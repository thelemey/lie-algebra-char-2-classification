"""Restriction of ordinary scalar cohomology for both series of Note 268.
Run python3 -B cohom269.py alongside series268.py and its input files.
"""
from series268 import base, mixed, W, I, zero, mul, put, combinations, cyclic
from model124 import rank
from negative124 import null

def cohomology(name):
    T,F,R,X,e,d=base(name)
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

def check(name):
    e=base(name)[4]
    B=mixed(name)
    forms=cohomology(name)
    degrees=[]
    blocks=[]
    for f,y in forms:
        deg=sorted({e[i]+e[j] for i,j in f})
        degrees.append(deg)
        blocks.extend({(i,j):u for (i,j),u in f.items() if e[i]+e[j]==h} for h in deg)
        if len(deg)>1:
            continue
        h,=deg
        def value(i,j):
            return y.get((min(i,j),max(i,j)),0)
        # Trilinear defect is F-invariant, so the first vector can be fixed.
        i=0
        for j in W:
            for k in W:
                w=[]
                for l,(p,q,r,c) in B[i][j].items():
                    if value(l,k):
                        w.append((p,q,r-h,mul[c][value(l,k)]))
                for l,(p,q,r,c) in B[j][k].items():
                    if value(l,i):
                        w.append((r-h,p,q,mul[c][value(l,i)]))
                for l,(p,q,r,c) in B[k][i].items():
                    if value(l,j):
                        w.append((q,r-h,p,mul[c][value(l,j)]))
                assert zero(tuple(w))
    expected=15 if name=='minus' else 14
    assert len(forms)==expected
    assert len(blocks)==rank(blocks)==15
    assert [v for v in degrees if len(v)>1]==([] if name=='minus' else [[-1,0]])
    print(name, "dim H2(124) =",len(forms),"degree blocks",degrees)
    print("Independent degree components:",rank(blocks),
          "homogeneous extensions:",sum(len(v)==1 for v in degrees))

if __name__=="__main__":
    for side in ('minus','plus'):
        check(side)
