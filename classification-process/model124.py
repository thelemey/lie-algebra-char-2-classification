"""A pencil of marked 124-dimensional tables. Notes 260-261. Python 3, no dependencies.

python3 -B model124.py
python3 -B model124.py --source   # also regenerate G and the cocycle via 257-258
python3 -B model124.py --export   # optional sparse text tables
"""
from itertools import combinations
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run without -O")

def multiply(a, b):
    u = 0
    while b:
        if b & 1:
            u ^= a
        a <<= 1
        if a & 8:
            a ^= 11
        b >>= 1
    return u

mul = [[multiply(i, j) for j in range(8)] for i in range(8)]
inv = [0] + [r.index(1) for r in mul[1:]]
I = range(60)
std = [{i: 1} for i in I]
X = [{12: 1}, {15: 1}, {16: 1}, {1: 1}, {2: 1}, {3: 1, 6: 3}]
cocycle = {(1,47):3, (1,51):6, (2,46):3, (2,50):6, (3,43):3,
           (12,23):3, (15,32):3, (15,36):3, (16,31):3, (16,35):3}
seed = {6:7,51:7,3:5,42:4,9:5,49:5,54:3,57:1,34:1,36:5,52:5,43:5,12:4,45:6,40:2}

def add(a, b, c=1):
    for j,t in b.items():
        d = a.get(j,0) ^ mul[c][t]
        if d:
            a[j] = d
        else:
            a.pop(j, None)

def combine(x, basis):
    r = {}
    for i,c in x.items():
        add(r, basis[i], c)
    return r

def put(piv, a):
    r = {j:t for j,t in a.items() if t}
    while r:
        j = max(r)
        if j not in piv:
            piv[j] = {k:mul[inv[r[j]]][v] for k,v in r.items()}
            return True
        add(r, piv[j], r[j])
    return False

def rank(rows):
    p = {}
    for r in rows:
        put(p, r)
    return len(p)

def bracket(tab, x, y):
    r = {}
    for i,c in x.items():
        for j,d in y.items():
            if tab[i][j]:
                add(r,tab[i][j],mul[c][d])
    return r

def read_even(source=False):
    a = [[{} for j in I] for i in I]
    path = Path(__file__).with_name('graded59_257.txt')
    for line in path.read_text().splitlines():
        i,j,*v = map(int,line.split())
        assert i < j < 59 and not a[i][j] and len(v)%2 == 0
        a[i][j] = a[j][i] = dict(zip(v[::2],v[1::2]))
    if source:
        from degree59 import table, reps
        G = table()
        assert G == [r[:59] for r in a[:59]]
        b0 = dict(reps(G))[1][0].copy()
        for i,j in combinations(range(59),2):
            add(b0, {(i,j): G[i][j].get(28,0)}, 2)
        assert b0 == cocycle
        print("Source 257 and b0 + 2 de_28^* from 258: OK")
    for (i,j),c in cocycle.items():
        a[i][j][59] = a[j][i][59] = c
    assert rank(v for row in a for v in row)==60
    assert all(not bracket(a,x,y) for x in X for y in X)
    return a

def action(a, parameter):
    # The column on the constant monomial. Bits 0,1,2 index degree-zero
    # directions and bits 3,4,5 index degree-minus-one directions.
    t = [{} for _ in I]
    t[59] = {0:1}
    t[0] = {7:4, 12:7, 18:7, 33:7}
    for k,j in enumerate((12,15,16,1,2,3)):
        t[j] = {1<<k:1}
    if parameter:
        t[7], t[8] = {0:2}, {0:1}
        t[4], t[5], t[6] = {4:6}, {2:6}, {1:3}
        t[3][1] = 5
        for i in (4,5,6,7,8):
            t[i]={k:mul[parameter][v] for k,v in t[i].items()}
        t[3][1]=mul[parameter][5]
    adj = [[bracket(a,x,y) for y in std] for x in X]
    w = [[v] for v in t]
    for mask in range(1,64):
        bit = mask & -mask
        k = bit.bit_length()-1
        col = [row[mask^bit] for row in w]
        for j in I:
            v = {l|bit:c for l,c in col[j].items() if not l&bit}
            add(v,combine(adj[k][j],col))
            w[j].append(v)
    for k,x in enumerate(X):
        for j in range(64):
            assert combine(x,[r[j] for r in w]) == ({} if j>>k&1 else {j|1<<k:1})
    return w

def moment(a, parameter):
    f = [{} for i in range(64)]
    f[31],f[47],f[55] = {53:7,54:6},{58:6},{55:6}
    f[57],f[58],f[59] = {53:4,54:2},{58:2},{52:6,48:7}
    f[60],f[61],f[62],f[63] = {55:2},{49:6,45:7},{42:6},{27:1}
    if parameter:
        f[59][56]=mul[2][parameter]
        f[61][57]=mul[2][parameter]
        f[62].update({53:mul[6][parameter],54:mul[2][parameter]})
        f[63][39]=mul[6][parameter]
    m = [f]
    for k,x in enumerate(X):
        for i in range(1<<k):
            col = []
            for j in range(64):
                v = bracket(a,x,m[i][j])
                if not j>>k&1:
                    add(v,m[i][j|1<<k])
                col.append(v)
            m.append(col)
    return m

def build(parameter=0, source=False):
    a = read_even(source)
    w = action(a, parameter)
    m = moment(a, parameter)
    assert rank(v for row in m for v in row)==60
    def shift(v):
        return {60+i:c for i,c in v.items()}
    tab = [x+list(map(shift,y)) for x,y in zip(a,w)]
    tab.extend([[shift(r[i]) for r in w]+v for i,v in enumerate(m)])
    return tab

def verify(tab, parameter):
    assert len(tab)==124 and all(len(r)==124 for r in tab)
    for i,row in enumerate(tab):
        assert not row[i]
        for j,t in enumerate(row):
            assert t==tab[j][i]
    count=0
    for i,j,k in combinations(range(124),3):
        v = combine(tab[i][j],tab[k])
        add(v,combine(tab[j][k],tab[i]))
        add(v,combine(tab[k][i],tab[j]))
        assert not v, (i,j,k,v)
        count+=1
    assert count==310124
    print("Alternating, Jacobi triples",count,"[F,F] = [W,W] = F")
    sq = [{} for _ in tab]
    for i,y in {3:{0:2},7:{7:3,8:2},8:{8:1},9:{9:1},22:{40:1,39:2},
                23:{38:1,39:1},59:{59:1},116:{8:2,9:2}}.items():
        sq[i] = y
    if parameter:
        sq[116][59]=mul[2][parameter]
    eta=mul[parameter][parameter]^parameter
    if eta:
        sq[7][59]=mul[4][eta]
        sq[8][59]=eta
    for i,op in enumerate(tab):
        for j,col in enumerate(op):
            assert combine(col,op)==combine(sq[i],tab[j]), (i,j)
    for x in X:
        y={}
        for i,c in x.items():
            add(y,sq[i],mul[c][c])
            for j,d in x.items():
                if j>i:
                    add(y,tab[i][j],mul[c][d])
        assert not y
    print("124 adjoint squares on 124 inputs: OK")
    return sq

def export(tab, name):
    with open(name,'w') as f:
        for i,j in combinations(range(len(tab)),2):
            if tab[i][j]:
                print(i,j,*(str(k)+' '+str(c) for k,c in sorted(tab[i][j].items())),file=f)

def field(m):
    def f(x,y):
        a,b=x&7,x>>3
        c,d=y&7,y>>3
        return (m[a][c]^m[b][d]) | ((m[a][d]^m[b][c]^m[b][d])<<3)
    return [[f(x,y)for y in range(64)]for x in range(64)]

def torus(tab,sq,m8,x):
    m=field(m8)
    inv=[0]+[r.index(1)for r in m[1:]]
    def add(a,b,c=1):
        for j,t in b.items():
            r=a.get(j,0)^m[c][t]
            if r:a[j]=r
            else:a.pop(j,None)
    def br(a,b):
        r={}
        for i,c in a.items():
            for j,d in b.items():
                if tab[i][j]:add(r,tab[i][j],m[c][d])
        return r
    def square(x):
        r={}
        for i,c in x.items():
            add(r,sq[i],m[c][c])
            for j,d in x.items():
                if j>i and tab[i][j]:add(r,tab[i][j],m[c][d])
        return r
    def reduce(rows):
        p={}
        for a in rows:
            a={j:t for j,t in a.items()if t}
            while a:
                j=max(a)
                if j not in p:
                    p[j]={i:m[t][inv[a[j]]]for i,t in a.items()}
                    break
                add(a,p[j],a[j])
        return p
    def null(rows):
        p=reduce(rows)
        for i in range(124):
            if i in p:continue
            u={i:1}
            for j,row in sorted(p.items()):
                c=0
                for l,t in row.items():c^=m[t][u.get(l,0)]
                if c:u[j]=c
            yield u
    y=square(x);u=square(y);v=square(u)
    d=v.copy();add(d,x)
    assert list(d)==[59] and len(reduce([x,y,u,v]))==4
    a=d[59]
    vals=list(range(8))+[8*a+i for i in range(8)]
    n=range(124)
    cols=[br(x,{i:1}) for i in n]
    mat=[{j:b[i] for j,b in enumerate(cols) if i in b} for i in n]
    def space(l):
        rows=[r.copy() for r in mat]
        for j in n:add(rows[j],{j:l})
        return list(null(rows))
    eig={i:space(i) for i in vals}
    print('delta and spectrum',a,[len(w) for w in eig.values()])
    assert [len(w) for w in eig.values()]==[4]+[8]*15
    # T has basis x,x^[2],x^[4],x^[8]. Evaluate every bracket in T
    # on a weight via its four coordinates in this basis.
    piv={}
    for h,col in enumerate((x,y,u,v)):
        t=col.copy()
        t[-1-h]=1
        for k in sorted(piv, reverse=True):
            if k in t:
                add(t,piv[k],t[k])
        k=max(t)
        assert k>=0
        piv[k]={i:m[b][inv[t[k]]] for i,b in t.items()}
    def coords(t):
        t=t.copy()
        for k in sorted(piv,reverse=True):
            if k in t:
                add(t,piv[k],t[k])
        assert all(k<0 for k in t)
        return tuple(t.get(-1-k,0)for k in range(4))
    total=0
    for i in vals[1:]:
        inner=[[br(b,c)for c in eig[i]]for b in eig[i]]
        assert len(reduce(t for row in inner for t in row))==3
        entries=[[coords(t)for t in row]for row in inner]
        for j in vals[1:]:
            if j==i:
                continue
            j2=m[j][j]
            j4=m[j2][j2]
            j8=m[j4][j4]
            def weight(t):
                return m[j][t[0]]^m[j2][t[1]]^m[j4][t[2]]^m[j8][t[3]]
            assert len(reduce({l:weight(t)for l,t in enumerate(row)}for row in entries))==8
            total+=1
    assert total==210
    print("All 15 bracket spans have dimension 3, all 210 polarizations have rank 8")

if __name__=="__main__":
    for parameter in (0,1,2):
        print("Marked model",int(parameter))
        table=build(parameter,not parameter and '--source' in sys.argv)
        squares=verify(table,parameter)
        if parameter in (0,1):
            torus(table,squares,mul,seed)
        if '--export' in sys.argv and parameter in (0,1):
            export(table,"model124_"+str(int(parameter))+".txt")
