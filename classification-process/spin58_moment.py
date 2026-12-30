"""Table identities for note 255. Only needs spin58.py."""
from spin58 import build, bits, act, total, add, mul, dual

def rank(columns):
    piv={}
    for v in columns:
        while v:
            i=v.bit_length()
            if i not in piv:
                piv[i]=v
                break
            v ^= piv[i]
    return len(piv)

def check():
    labels,ad,_=build()
    S={s:1<<labels.index(s) for s in labels}
    h,t,f,g=[S[s] for s in ('h','t','f','g')]
    def op(x):
        return add(*[ad[i] for i in bits(x)])
    def br(x,y):
        return act(op(x),y)
    D=[s for s in labels if s.startswith('d')]
    V=[s for s in labels if s.startswith(('v','V'))]
    W=[1<<(i+26) for i in range(32)]
    test=[h,g]+[S[s] for s in V]
    assert rank([br(g,x) for x in S.values()])==len(test)==10
    assert all(not br(g,x) for x in test+[S[s] for s in D])
    assert rank([br(g,x) for x in S.values()]+test)==10
    for family,z in [(D,h),(V,g)]:
        for i in family:
            assert not any(mul(op(S[i]),op(S[i])))
            for j in family:
                assert br(S[i],S[j])==(z if (dual(i)==j if z==h else
                    i[1:]==j[1:] and i[0]!=j[0]) else 0)
    for i in V:
        assert br(h,S[i])==S[i]
        for j in D:
            assert br(S[j],S[i]) & ~sum(S[s] for s in V) == 0
    q=lambda s: sum(1<<int(i) for i in s[1:])
    w=W[16]^W[31]
    vectors=[W[q(s)] for s in D]+[w]
    def column(x):
        return sum(br(y,x)<<(58*i) for i,y in enumerate(test))
    assert rank(map(column,W))==25 and all(not column(v) for v in vectors)
    for v in vectors:
        assert br(t,v)==(w if v==w else 0)
        for s in D:
            assert br(S[s],v)==(w if v==W[q(dual(s))] else 0)
    print("Centralizer 16, image 10, simultaneous kernel 7, all moment tests passed.")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check()
