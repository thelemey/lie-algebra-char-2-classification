"""Восстановление скобки и точные вычисления над F2. Python 3.10+."""
from pathlib import Path
import sys, json, random
from itertools import combinations
from functools import reduce
from operator import xor
ROOT=Path(__file__).resolve().parent

def read(f):
    return json.loads((ROOT/f).read_text(encoding="utf-8"))

def bits(x):
    while x:
        y=x & -x
        yield y.bit_length()-1
        x^=y

def add(D,x,m=0):
    while x:
        i=x.bit_length()-1
        if i not in D:
            D[i]=(x,m)
            return True,m
        y,n=D[i]
        x^=y
        m^=n
    return False,m

def basis(V):
    D={}
    return [x for x in V if add(D,x)[0]]

def kernel(V):
    D={}
    for i,x in enumerate(V):
        new,u=add(D,x,1<<i)
        if not new: yield u

def coord(V):
    D={}
    for i,x in enumerate(V): assert add(D,x,1<<i)[0]
    def get(x):
        new,y=add(D,x)
        assert not new, "Нет замкнутости"
        return y
    return get

def combine(V,x):
    return reduce(xor,(V[i] for i in bits(x)),0)

def pack(V,d):
    return sum(x<<(d*i) for i,x in enumerate(V))

def rows(x,d):
    return [(x>>(d*i))&((1<<d)-1) for i in range(d)]

def mul(x,y,d):
    Y=rows(y,d)
    return pack((combine(Y,z) for z in rows(x,d)),d)

def bracket(x,y,d):
    return mul(x,y,d)^mul(y,x,d)

def close(gens,n):
    V=basis(gens)
    D={}
    for x in V: add(D,x)
    for i,x in enumerate(V):
        for y in V[:i]:
            z=bracket(x,y,n)
            if add(D,z)[0]: V.append(z)
    return V

def structure(A):
    n=len(A[0])
    assert all(len(row)==n and max(row)<(1<<n) for row in A)
    V=close([pack(row,n) for row in A],n)
    get=coord(V)
    return [[get(bracket(x,y,n)) for y in V] for x in V]

def KKP(which):
    # §3 статьи Кондратьевой и Кузнецова, два бита на показатель.
    def M(r):
        return [sum(1<<(2*i) for i in I) for I in combinations(range(6),r)]
    top=M(6)[0]
    def times(f,g):
        return reduce(xor,(1<<(x^y) for x in bits(f) for y in bits(g) if not x&y),0)
    def diff(f,i):
        return sum(1<<(x-i) for x in bits(f) if x&(3*i))
    def pb(f,g):
        return reduce(xor,(times(diff(f,i),diff(g,i)) for i in M(1)),0)&~1
    Z=sum(1<<(2*x) for x in M(1))
    V=[1<<i for i in M(1)+M(2)]
    U=[(1<<i)^(1<<(top^i)) for i in M(3) if i<top^i]
    V+=U
    if which==2:
        V+=[Z]+[times(Z,1<<i) for i in M(1)]
        V+=[(1<<i)^times(Z,1<<(top^i)) for i in M(4)]+[times(Z,u) for u in U]
    get=coord(V)
    return [[get(pb(x,y)) for y in V] for x in V]

def der(A):
    # Переменные u_ij задачи D(e_i)=sum_j u_ij e_j.
    d=len(A)
    At=[[sum(1<<j for j,y in enumerate(row) if y>>k&1) for k in range(d)] for row in A]
    D={}
    for i,j in combinations(range(d),2):
        a=sum(1<<(d*r) for r in bits(A[i][j]))
        for k in range(d):
            add(D,(a<<k)^(At[j][k]<<(d*i))^(At[i][k]<<(d*j)))
    V=[]
    for i in range(d*d):
        if i in D:continue
        v=1<<i
        for j in sorted(D):
            if (D[j][0]&v).bit_count()%2: v^=1<<j
        V.append(v)
    return V

def nilclass(H,d):
    if not H:return 0
    V=H
    for s in range(1,len(H)+1):
        U=basis(bracket(x,y,d) for x in H for y in V)
        if not U: return s
        if len(U)>=len(V):return None
        V=U

def powers(x,d):
    D={}
    for _ in range((d-1).bit_length()): x=mul(x,x,d)
    T=[]
    while add(D,x)[0]:
        T.append(x)
        x=mul(x,x,d)
    assert len(basis(mul(x,x,d) for x in T))==len(T)
    return T

def envelope(L,d):
    E=L.copy()
    D={}
    for x in L:add(D,x)
    for x in E:
        y=mul(x,x,d)
        if add(D,y)[0]:E.append(y)
    return E

def verify(A,idx,samples=60):
    d=len(A)
    L=[pack(a,d) for a in A]
    assert len(basis(L))==d
    for i in range(d):
        assert A[i][i]==0
        for j in range(i):
            assert A[i][j]==A[j][i]
            assert bracket(L[i],L[j],d)==combine(L,A[i][j])
    E=envelope(L,d)
    get=coord(E)
    for x,y in combinations(E,2):
        assert get(bracket(x,y,d))<1<<d
    Der=der(A)
    DC=coord(Der)
    for x in E:DC(x)
    extra=basis(E+Der)[len(E):]
    dc=coord(E+extra)
    outer=E[d:]+extra
    outseries=[len(outer)]
    while outer:
        U=basis(dc(bracket(x,y,d))>>d for x,y in combinations(outer,2))
        if len(U)==len(outer):break
        outseries.append(len(U))
        outer=[combine((E+extra)[d:],u) for u in U]
    R=random.Random(9000+idx)
    best=0
    cert=None
    carts={}
    for n in [d,len(E)]:
        for i in range(samples):
            mask=R.randrange(1,1<<n)
            x=combine(E,mask)
            T=powers(x,d)
            if not T:continue
            if len(T)<best and n!=d:continue
            v=[bracket(y,T[0],d) for y in E]
            C=list(kernel(v))
            H=list(kernel(v[:d]))
            if len(T)>best or len(T)==best and len(C)<len(cert['C']):
                best=len(T)
                cert=dict(mask=mask,T=[get(y) for y in T],C=C,h=len(H))
            if n==d and (len(H),len(T)) not in carts:
                cl=nilclass([combine(L,m) for m in H],d)
                if cl:carts[len(H),len(T)]=dict(x=mask,H=H,t=len(T),cl=cl)
            if n>d and best==len(cert['C']):break
        if n==len(E) or cert and best==len(cert['C']):break
    return dict(i=idx,d=d,e=len(E),der=len(Der),outer=outseries,rank=best,exact=len(cert['C'])==best,cert=cert,
                cartan=list(carts.values()),extra=[rows(z,d) for z in extra],ad=A)

def unitary(n):
    def product(x,y):
        return (0,1,2,3)[x] if y==1 else (0,2,3,1)[x] if y==2 else (0,3,1,2)[x] if y==3 else 0
    U=[]
    for i in range(n-1):
        u=[0]*(n*n)
        u[(n+1)*i]=u[(n+1)*(i+1)]=1
        U.append(tuple(u))
    for i,j in combinations(range(n),2):
        for a in (1,2):
            u=[0]*(n*n)
            u[n*i+j]=a
            u[n*j+i]=product(a,a)
            U.append(tuple(u))
    get=coord([pack(u,2) for u in U])
    def mm(a,b):
        return pack([reduce(xor,(product(a[n*i+t],b[n*t+j]) for t in range(n)),0) for i in range(n) for j in range(n)],2)
    return [[get(mm(a,b)^mm(b,a)) for b in U] for a in U]

def run(i):
    if i in (57,59):A=unitary(3 if i==57 else 5)
    elif i==58:A=read('gn.json')
    elif i>=55:A=KKP(i-54)
    else:A=structure(read('bases.json')[i]['rows'])
    z=verify(A,i)
    print(i,z['d'],z['e'],z['der'],z['rank'],z['exact'],[(len(c['H']),c['t']) for c in z['cartan']],flush=True)
    (ROOT/'results').mkdir(exist_ok=True)
    (ROOT/'results'/f'{i}.json').write_text(json.dumps(z,indent=1))
    if len(A)<=31:
        (ROOT/'fin').mkdir(exist_ok=True)
        (ROOT/'fin'/f'{i}.txt').write_text(str(len(A))+'\n'+'\n'.join(' '.join(map(str,row)) for row in A))

if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    ids=list(map(int,sys.argv[1:])) or list(range(60))
    with ProcessPoolExecutor(5) as pool:
        list(pool.map(run,ids))
