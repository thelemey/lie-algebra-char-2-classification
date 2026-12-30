"""Note 276. Position of the line of L1, using the intrinsic tests of 274."""
from intrinsic274 import models, diag, obstruction, act, put, null, bracket, dot, rank

def check():
    T = models('plus')[0][1]
    f = {59:1, 90:1, 105:1, 111:1, 116:6}
    U,w,C = diag(T)
    Q,L = obstruction(U,w,C,[f])
    H,K = act(U,Q,L,False)
    assert len(H)==110 and rank(K+L)==5 and rank(Q+L)==15
    p = {}
    for v in K:
        put(p,v)
    ann = list(null(p,124))
    D = [bracket(U,h,y) for h in H for y in ann]
    assert rank(D)==119 and all(not dot(L[0],x) for x in D)
    print("line L1 inside P, outside P4")

if __name__=="__main__":
    check()
