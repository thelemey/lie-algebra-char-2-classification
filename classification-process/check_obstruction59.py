"""Checks for 208. Standard Python 3.10+, no third-party dependencies.

A term is (power of lambda, word). Symmetric differences
implement addition over F_2. Cancellations use only scalar commutators.
The relations for d are read from the 26 matrices of 204.
"""
from functools import lru_cache, reduce
from itertools import combinations
from operator import xor
from spin58 import generate, com, zero

names = tuple('u'+str(i) for i in range(4))+tuple('U'+str(i) for i in range(4))
p0,p1,p2,p3,q0,q1,q2,q3=range(8)
unit=frozenset({(0,())})
def add(*args):
    return reduce(xor,args,frozenset())

def scale(a,n):
    return frozenset((r+n,w) for r,w in a)

def comm(i,j):
    if i^j==4:
        return scale(unit,1)
    if twisted and {i,j} in ({p2,p3},{q0,q1}):
        return unit
    return frozenset()

@lru_cache(None)
def normal(w):
    # Repeated letters are left as powers. No values for squares are used.
    for r in range(len(w)-1):
        a,b=w[r:r+2]
        if a>b:
            u,v=w[:r],w[r+2:]
            return add(normal(u+(b,a)+v),
                       *(scale(normal(u+v),e) for e,_ in comm(a,b)))
    return frozenset({(0,w)})

def poly(*terms):
    return add(*(scale(normal(w),n) for n,*letters in terms for w in [tuple(letters)]))

def mul(a,b):
    return add(*(scale(normal(x+y),r+s) for r,x in a for s,y in b))

def bracket(a,b):
    return add(mul(a,b),mul(b,a))

def run():
    global twisted
    twisted=False
    m=generate()
    for i,j in combinations(range(4),2):
        k,l=sorted(set(range(4))-{i,j})
        assert com(m['u'+str(i)],m['v'+str(j)])==m[f'd{i}{j}']
        assert com(m['U'+str(i)],m['V'+str(j)])==m[f'd{k}{l}']
    lifts={}
    for i,j in combinations(range(4),2):
        k,l=sorted(set(range(4))-{i,j})
        name=f'd{i}{j}'
        a=poly((-1,i,j),(-1,k+4,l+4))
        lifts[name]=a
        for r,x in enumerate(names):
            target=com(m[name],m[x])
            want=add(*(poly((0,t)) for t,v in enumerate(names) if m[v]==target))
            assert target==zero or want
            assert bracket(a,poly((0,r)))==want
    euler=add(*(poly((-1,i,i+4)) for i in range(4)))
    for a,b in combinations(lifts,2):
        want=euler if set(a[1:]).isdisjoint(b[1:]) else frozenset()
        assert bracket(lifts[a],lifts[b])==want
    print("Ordinary pairing: 12 mixed brackets, 48 actions and 15 commutators verified")
    # Negative check. The argument does not carry over to [f,d23]=1.
    twisted=True
    normal.cache_clear()
    lifts={}
    for i in (0,1):
        for j in (2,3):
            k,l=1-i,5-j
            name=f'd{i}{j}'
            a=poly((-1,i,j),(-1,k+4,l+4),(-2,i,l+4))
            lifts[name]=a
            for r,x in enumerate(names):
                target=com(m[name],m[x])
                want=add(*(poly((0,t)) for t,v in enumerate(names) if m[v]==target))
                assert target==zero or want
                assert bracket(a,poly((0,r)))==want
    left=bracket(lifts['d02'],lifts['d13'])
    right=bracket(lifts['d03'],lifts['d12'])
    assert not add(left,right)
    print("Twisted pairing: the proposed nonzero sum actually vanishes")

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    run()
