#!/usr/bin/env python3
"""Polynomial calculation for note 34. Here A,B,P,Q stand for their square roots."""
from check_sixteen import I,O,A,B,P,Q,mul,put,apply,table
def sq(x):return mul(x,x)
def sum_vec(*pairs):
    result={}
    for c,v in pairs:
        for i,k in v.items():put(result,i,mul(c,k))
    return result
def add(seq):
    a=O
    for v in seq:a^=v
    return a
def center():
    T=[[{i:sq(t) for i,t in vec.items()} for vec in col] for col in table()]
    a,b=sq(A),sq(B)
    def br(x,y):return sum_vec(*[(v,apply(T[i],y)) for i,v in x.items()])
    def unit(j):return {j:I}
    def g(x,y):
        return add(mul(v,y.get(i^1 if i<8 else i^7,O)) for i,v in x.items())
    u={0:P,2:Q,6:b^B,7:a^A,8:mul(P,Q,A^B),9:mul(Q,A^B^I),10:mul(P,A^B^I),11:A^B,12:mul(A^I,B)}
    lam=mul(A^I,B^I,A^B)
    V=[unit(i) for i in range(16)]
    proj=[sum_vec((lam,x),(I,br(u,x))) for x in V]
    for v in proj:assert not br(u,v)
    # lambda times the projection onto C. The images of its brackets
    # commute with one another modulo k u.
    from itertools import combinations
    D=[br(v,w) for v,w in combinations(proj,2)]
    D=[v for v in D if v]
    pivot=11
    for x,y in combinations(D,2):
        v=br(x,y)
        assert not sum_vec((u[pivot],v),(v.get(pivot,O),u))
    print("Dimension 16: D^2 = lambda D and [[C,C],[C,C]] contained in k u")
if __name__=="__main__":center()
