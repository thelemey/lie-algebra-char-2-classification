"""Separate necessary central coordinates by the grading in note 257."""
from grading59 import (classes, symbols, verify_torus, squares, power, test, table, bracket0, G,
                        Rows, rank, combine, kernel, mul, combinations, mm)
from centres59 import inv, comm, matrix, equations, inverse

def reps(A):
    rows,deg=classes()
    for w in range(-1,5):
        cols=[(i,j) for i,j in combinations(range(59),2) if deg[i]+deg[j]==w]
        piv=Rows()
        for u in range(59):
            if deg[u]==w:
                assert piv.insert({(i,j):A[i][j].get(u,0) for i,j in cols})
        yield w,[v for v in kernel(rows[w],cols) if piv.insert(v)]

def forms(A,images):
    for i in range(1,8):
        vs=images[i]
        inner=[[bracket0(A,x,y) for y in vs] for x in vs]
        assert rank(x for row in inner for x in row)==2
        mats=[]
        for j in range(1,8):
            if j==i:
                continue
            y=images[j][0]
            l=next(iter(y))
            def evaluate(t):
                return mul[inv[y[l]]][bracket0(A,t,y).get(l,0)]
            mats.append([[evaluate(t) for t in row] for row in inner])
        B=mats[0]
        C=next(M for M in mats if M!=B)
        Bi=inverse(B)
        yield vs,Bi,mm(Bi,C)

def main():
    symbols()
    images=verify_torus()
    A=table()
    data=list(forms(A,images))
    p=squares(A)
    for x in [
        {54: 3, 7: 5, 42: 7, 27: 3, 35: 5, 37: 2, 1: 2, 6: 7, 25: 3, 58: 5, 4: 6, 43: 4, 20: 5, 50: 7, 14: 1},
        {15: 2, 25: 4, 54: 3, 45: 5, 18: 1, 51: 6, 4: 6, 31: 6, 14: 4, 19: 1, 2: 7, 12: 6, 42: 6, 29: 6, 22: 1},
        {39: 6, 3: 6, 45: 6, 31: 2, 25: 7, 35: 7, 16: 6, 57: 6, 50: 2, 41: 7, 49: 4, 54: 2, 20: 1, 29: 5, 37: 6},
        {27: 3, 1: 2, 36: 5, 45: 2, 23: 4, 37: 7, 25: 3, 53: 2, 17: 5, 26: 6, 7: 6, 39: 6, 46: 7, 18: 3, 0: 6},
        {43: 7, 37: 5, 19: 7, 50: 7, 25: 7, 30: 3, 20: 7, 42: 5, 0: 1, 11: 7, 52: 1, 27: 5, 1: 5, 26: 3, 13: 5}]:
        y=power(A,p,x)
        z=power(A,p,y)
        assert power(A,p,z)==x and rank([x,y,z])==3
        t=test(A,x)
        assert t
        data.extend(forms(A,t))
    bas=[]
    for w,Z in reps(A):
        rows=Rows()
        for vs,Bi,D in data:
            equations(rows,{i:comm(mm(Bi,matrix(z,vs)),D) for i,z in enumerate(Z)})
        print("degree, dimension, remainder",w,len(Z),len(Z)-len(rows))
        bas.extend(combine(v,Z) for v in kernel(rows,range(len(Z))))
    assert len(bas)==8
    q=Rows()
    for vs,Bi,D in data:
        ops=[mm(Bi,matrix(z,vs)) for z in bas]
        co={(i,j):comm(ops[i],ops[j]) for i,j in combinations(range(len(bas)),2)}
        co.update({(i,i):mm(X,X) for i,X in enumerate(ops)})
        equations(q,co,True)
    assert list(q.pivots.values())==[{(0,5):1,(1,4):1,(2,7):7,(3,6):1}]
    print("square constraints",len(q))
    for k,r in q.pivots.items():
        print(k,r)
if __name__=="__main__":
    main()
