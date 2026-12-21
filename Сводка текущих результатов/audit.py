"""Проверка сохранённых сертификатов и представителей без повторного поиска."""
from verify import *
from iso import iso,thin
from simple import orbit
from collections import defaultdict
data=[read(f'results/{i}.json') for i in range(60)]
word=read('rank-one.json')
assert data[45]['ad']==thin(read('po.json'))
iso(data[45]['ad'],KKP(1),read('isomorphism.json'))
assert data[55]['ad']==KKP(1) and data[56]['ad']==KKP(2)
iso(data[53]['ad'],data[39]['ad'],read('N1-5.json'))
assert data[20]['ad']==data[22]['ad']
assert data[42]['ad']==data[43]['ad']
envelopes=[]
def check_cartan(L,H,d):
    assert H and len(H)==len(basis(H))
    assert nilclass([combine(L,m) for m in H],d)
    D={}
    for x in H:add(D,x)
    def rem(x):
        for j in sorted(D,reverse=True):
            if (x>>j)&1:x^=D[j][0]
        return x
    Z=[pack([rem(combine(rows(y,d),h)) for h in H],d) for y in L]
    K=list(kernel(Z))
    assert len(basis(K+H))==len(K)==len(H)
for i,z in enumerate(data):
    d=z['d']
    A=z['ad']
    Y=[1<<j for j in range(d)]
    for j in word[str(i)]:Y=[combine(A[j],x) for x in Y]
    assert len(basis(Y))==1 and orbit(next(x for x in Y if x),A)
    v=sum(1<<j for j,x in enumerate(Y) if x)
    At=[[sum(1<<j for j,y in enumerate(row) if y>>k&1) for k in range(d)] for row in A]
    assert orbit(v,At)
    L=[pack(a,d) for a in A]
    E=L.copy()
    for x in E:
        y=mul(x,x,d)
        if len(basis(E+[y]))>len(E):E.append(y)
    assert len(E)==z['e']
    envelopes.append(E)
    c=z['cert']
    T=powers(combine(E,c['mask']),d)
    assert T==[combine(E,y) for y in c['T']]
    assert z['exact'] and len(T)==z['rank']
    col=[bracket(y,T[0],d) for y in E]
    assert list(kernel(col))==c['C'] and len(c['C'])==len(T)
    assert len(list(kernel(col[:d])))==c['h']
    for w in z['cartan']:
        check_cartan(L,w['H'],d)
        Q=powers(combine(L,w['x']),d)
        assert len(Q)==w['t']
        assert w['H']==list(kernel([bracket(x,Q[0],d) for x in L]))
    if (ROOT/f'fin/{i}.txt').exists():
        assert list(map(int,(ROOT/f'fin/{i}.txt').read_text().split()))==[d]+sum(A,[])
print('OK: 60 certificates and two isomorphisms')
em={0:1,2:2,1:1,6:1,57:1,7:2,11:3,10:2,21:1,9:1,20:4,14:2,17:6,16:3,15:5,5:6,3:6,4:8,13:3,19:3,18:4,27:4,23:4,24:10,25:6,26:4}
n=0
for ln in (ROOT/'finite.log').read_text().splitlines():
    i,aut,lt,lo,et,eo,*rest=map(int,ln.split())
    z=data[i]
    E=envelopes[i]
    d=z['d']
    L=E[:d]
    get=coord(E)
    assert lo==em[20 if i==22 else i]
    totals=defaultdict(list)
    records=set()
    for line in (ROOT/f'fin/{i}.orbits').read_text().splitlines():
        assert line not in records
        records.add(line)
        kind,*fields=line.split()
        elems=list(map(int,fields))
        if kind in ('G','A'):
            totals[kind].append(1)
            continue
        count,*V=elems
        assert count>0 and aut%count==0
        n+=1
        if kind=='H':
            check_cartan(L,V,d)
            totals[len(V)].append(count)
        else:
            assert kind in ('L','E') and len(V)==(1 if kind=='L' else d)
            y=combine(L,V[0]) if kind=='L' else pack(V,d)
            assert get(y) and mul(y,y,d)==y
            totals[kind].append(count)
    assert len(totals['G'])==1 and len(totals['A'])==(0 if i==21 else aut)
    if len(E)==d:totals['E']=totals['L']
    assert [lt,lo,et,eo]==[v for k in ('L','E') for v in (sum(totals[k]),len(totals[k]))]
    assert rest==[v for k in sorted(x for x in totals if isinstance(x,int)) for v in (k,sum(totals[k]),len(totals[k]))]
print('OK: 26 primary finite models, one duplicate,',n,'saved orbit representatives')
