"""Small identity check for note 254. Uses spin58.py unchanged."""
from spin58 import build, verify_algebra, bits, mul, add, act
from itertools import combinations

def check():
    labels,ad,b = build()
    verify_algebra(labels,ad,b)
    def S(s):
        return 1<<labels.index(s)
    def op(x):
        return add(*[ad[i] for i in bits(x)])
    def br(x,y):
        return act(op(x),y)
    def form(x,y):
        return (act(b,x)&y).bit_count()%2
    zero = (0,)*58
    h,t,f,g = map(S,['h','t','f','g'])
    v = (1<<26) | (1<<41)
    w = br(f,v)
    assert w == v<<16
    assert br(g,w)==0
    assert br(t,g)==g and br(t,w)==w
    assert not br(h,g) and not br(h,w)
    assert mul(op(v),op(v))==op(h)
    assert mul(op(w),op(w))==mul(op(g),op(g))==zero
    U = [1<<(26+i) for i in range(16) if i.bit_count()%2==0]
    assert len(U)==8 and all(act(b,x) in U for x in U)
    for x in U:
        assert br(h,x)==br(t,x)==0
        assert br(x,g)==form(v,x)*w
        assert br(x,w)==form(v,x)*g
        assert form(x,w)==0
        assert mul(op(x),op(x)) in (zero,op(t),op(t^h))
    for x,y in combinations(U,2):
        assert br(x,y)==0
    d,e = S("d01"),S("d23")
    assert br(d,e)==h
    assert br(d,g)==br(e,g)==0
    assert br(h,d)==br(h,e)==0 and br(t,d)==d and br(t,e)==e
    print("All identities for the obstruction on the two 16-dimensional blocks hold.")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check()
