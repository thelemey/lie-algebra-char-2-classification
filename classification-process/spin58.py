"""Exact construction and verification for notes 204 and 205. Python 3.10+."""
from itertools import combinations as comb
from functools import reduce
from operator import xor

def bits(x):
    while x:
        a=x&-x
        yield a.bit_length()-1
        x^=a

def total(xs):
    return reduce(xor,xs,0)

def mat(fn):
    return tuple(map(fn,range(32)))

def act(a,x):
    return total(a[i] for i in bits(x))

def mul(*args):
    return reduce(lambda a,b: tuple(act(a,x) for x in b),args)

def add(*args):
    return tuple(map(total,zip(*args)))

def com(a,b):
    return add(mul(a,b),mul(b,a))

zero=mat(lambda i:0)
I=mat(lambda i:1<<i)
p=[mat(lambda i:0 if i>>j&1 else 1<<(i^(1<<j))) for j in range(4)]
q=[mat(lambda i:1<<(i^(1<<j)) if i>>j&1 else 0) for j in range(4)]
s=mat(lambda i:1<<(i^16))
dt=mat(lambda i:1<<i if i&16 else 0)
h=mat(lambda i:1<<i if (i%16).bit_count()%2 else 0)
b=add(mul(*p),mul(*q),mat(lambda i:1<<i if (i%16).bit_count() in (2,3) else 0))
def generate():
    m={'h':h,'t':dt,'f':s,'g':mul(s,add(mul(h,dt),b,I))}
    for i,j in comb(range(4),2):
        k,l=sorted(set(range(4))-{i,j})
        m[f'd{i}{j}']=mul(s,add(mul(p[i],p[j]),mul(q[k],q[l])))
    for i in range(4):
        m[f'u{i}']=p[i]
        m[f'U{i}']=mul(s,q[i])
        for a in ('u','U'):
            m[chr(ord(a)+1)+str(i)]=com(m['g'],m[a+str(i)])
    return m

def dual(x):
    return {'h':'t','t':'h','g':'f','f':'g','u':'V','U':'v','V':'u','v':'U'}[x[0]]+x[1:] if x[0]!='d' else 'd'+''.join(i for i in '0123' if i not in x)


def flatten(a):
    n=len(a)
    return sum(x<<(n*i) for i,x in enumerate(a))

def echelon(m):
    base={}
    def red(v,c=0):
        while v and (i:=v.bit_length()) in base:
            w,d=base[i]
            v^=w
            c^=d
        return v,c
    for i,a in enumerate(m):
        v,c=red(flatten(a),1<<i)
        assert v, "dependent matrices"
        base[v.bit_length()]=v,c
    def coords(a):
        v,c=red(flatten(a))
        assert not v, "outside the span"
        return c
    return coords

def build():
    """Columns of adjoint matrices. The first 26 coordinates give S."""
    m=generate()
    labels=list(m)
    mats=list(m.values())
    duals=[labels.index(dual(x)) for x in labels]
    pair=[1<<i for i in duals]+[1<<(26+(i^15)) for i in range(32)]
    coords=echelon(mats)
    even=[tuple([coords(com(a,b)) for b in mats]+[x<<26 for x in a])
          for a in mats]
    def moment(i,j):
        return total(1<<d for d,a in zip(duals,mats) if a[i]>>(j^15)&1)
    odd=[tuple([a[i]<<26 for a in mats]+[moment(i,j) for j in range(32)])
         for i in range(32)]
    return labels,even+odd,pair

def verify_algebra(labels,ad,pair):
    n=len(ad)
    assert n==58 and len(labels)==26
    for i,a in enumerate(ad):
        assert len(a)==n and a[i]==0 and max(a)<1<<n
        for j,b0 in enumerate(ad):
            assert a[j]==b0[i]
            assert com(a,b0)==add((0,)*n,*(ad[r] for r in bits(a[j])))
            assert all(bool(a[j]&pair[k])==bool(a[k]&pair[j]) for k in range(n))
        assert pair[i]!=1<<i and act(pair,pair[i])==1<<i
    print("Jacobi and invariant alternating form:",n*(n-1)*(n-2)//6,"triples")
    z=tuple([0]*26+[x<<26 for x in I])
    coords=echelon(ad+[z])
    assert mul(z,z)==z
    for i,a in enumerate(ad):
        assert com(a,z)==(a if i>=26 else (0,)*n)
    squares={i:c for i,a in enumerate(ad) if (c:=coords(mul(a,a)))}
    assert squares=={0:1,1:2,2:1<<58,26:3,41:2,42:3^(1<<58),57:2^(1<<58)}
    print("Adjoint squares in the 59-dimensional envelope:",len(squares),"nonzero")
    # Weights of (h,t) on S. Check the three perfect pairings.
    assert labels[:4]==['h','t','f','g']
    weights={'f':2,'g':2,'d':2,'u':1,'V':1,'U':3,'v':3,'h':0,'t':0}
    w=[weights[x[0]] for x in labels]
    assert [w.count(i) for i in range(4)]==[2,8,8,8]
    for i in range(26):
        for j in range(2):
            assert ad[j][i]==(1<<i if w[i]>>j&1 else 0)
        if w[i]:
            for j in range(26):
                if w[i]==w[j]:
                    assert ad[i][j]==(w[i]//2+2*(w[i]%2) if pair[i]==1<<j else 0)
    # Relations used to force g from the normalized part.
    uv=[i for i,x in enumerate(labels) if x[0] in 'uU']
    vv=[i+2 for i in uv]
    assert [ad[3][i] for i in uv]==[1<<i for i in vv]
    assert all(ad[2][j]==1<<i and ad[3][j]==0 for i,j in zip(uv,vv))
    assert all(ad[i][j]<1<<10 for i in uv for j in vv)
    assert all(ad[i][j]==(4 if (labels[i][1]==labels[j][1] and i!=j) else 0)
               for i in uv for j in uv)
    assert all(ad[2][i]==0 for i in uv)
    print("S weights and relations verified")

def verify_changes(labels,ad,pair):
    # Coefficient by coefficient, with formal parameter of degree one.
    a=[tuple(x[:26]) for x in ad[:26]]
    eye=tuple(1<<i for i in range(26))
    nil=(0,)*26
    def br(x,y):
        return total(act(a[i],y) for i in bits(x))
    def check(maps):
        assert maps[0]==eye
        for i,j in comb(range(26),2):
            for d in range(1,2*len(maps)-1):
                lhs=total(br(maps[k][i],maps[d-k][j])
                          for k in range(len(maps)) if 0<=d-k<len(maps))
                assert lhs==(act(maps[d],a[i][j]) if d<len(maps) else 0)
    for i,x in enumerate(labels):
        if x[0] in 'uUfg':
            tr=tuple(1<<i if pair[i]==1<<j else 0 for j in range(26))
            assert mul(a[i],a[i])==nil and mul(tr,tr)==nil
            assert mul(a[i],tr)==mul(tr,a[i])==nil
            check([eye,a[i],tr])
        if x[0]=='d':
            n=list(mul(a[2],a[i]))
            n[3]=1<<i
            n[labels.index(dual(x))]=4
            assert not any(n[j] for j,y in enumerate(labels) if y[0] in 'uUthf')
            assert mul(n,n)==nil
            check([eye,n])
    deg={'f':2,'g':-2,'u':1,'U':1,'v':-1,'V':-1,'d':0,'h':0,'t':0}
    d=[deg[x[0]] for x in labels]
    assert all(d[i]+d[j]==d[k] for i in range(26) for j in range(26)
               for k in bits(a[i][j]))
    print("16 polynomial changes and the grading verified")

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    data=build()
    verify_algebra(*data)
    verify_changes(*data)
