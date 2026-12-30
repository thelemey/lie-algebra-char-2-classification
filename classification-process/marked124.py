"""Finite checks for the uniform proof in Note 261. No third-party packages."""
from model124 import read_even, action, X, I, bracket, rank, put, add, mul

A = read_even()
H, U, R, S = range(7,22), range(22,38), range(38,53), range(53,59)
H0 = [j for j in H if j not in (12,15,16)]
V0 = range(4,7)
degrees = [-2]+[-1]*6+[0]*15+[1]*16+[2]*15+[3]*6+[1]

def wt(i):
    return bin(i & 7).count("1") + 2*bin(i >> 3).count("1")

def checks():
    # The cocycle has weight 1. Treat z as a vector of degree 1
    # when grading the adjoint target F.
    assert all(degrees[k]==degrees[i]+degrees[j]
               for i in I for j in I for k in A[i][j])
    for lo,hi,indices,cols in [(H0,U,X[:3],[23,32,31]), (V0,R,X[3:],[47,46,43])]:
        assert all(59 not in A[i][j] for i in lo for j in hi)
        assert [[bracket(A,x,{i:1}).get(59,0) for i in cols] for x in indices] == [
            [3,0,0],[0,3,0],[0,0,3]]
    assert all(set(A[i][j])<=set(H0) for i in V0 for j in U)
    assert all(set(A[i][j])<=set(H0) for i in H0 for j in H0)
    derived = [A[i][j] for i in H0 for j in H0]
    assert rank(derived)==11
    assert all((mul[2][v.get(7,0)] ^ v.get(8,0))==0 for v in derived)
    assert A[9][4]=={4:1} and A[9][5]=={5:1} and A[8][6]=={6:1}
    assert A[8][0]=={0:1}
    print("Pairing ranks 3, 3. Stabilizer dimension 12, derived dimension 11.")

def leading(t):
    m = action(A,t)
    ans = {}
    for i in H0+list(range(22,59)):
        op = []
        for j,r in enumerate(m[i]):
            v = r.copy()
            if i in H0:
                add(v,{j:m[i][0].get(0,0)})
            d = wt(j)-degrees[i]
            assert all(wt(k)<=d for k in v)
            op.append({k:c for k,c in v.items() if wt(k)==d})
        ans[i]=op
    return ans

def bound():
    m = leading(0)
    # Entries are affine functions of t, so two equal values suffice.
    assert m==leading(1)
    # A variable is f_{l,j} at position 60*j+l. f(1)=0.
    piv = {}
    for l in I:
        put(piv,{l:1})
    for i,op in m.items():
        for j,v in enumerate(op):
            rows = [{60*k+l:c for k,c in v.items()} for l in I]
            for k,r in enumerate(A[i]):
                for l,c in r.items():
                    add(rows[l],{60*j+k:c})
            for row in rows:
                if row:
                    put(piv,row)
    assert len(piv)==3839
    assert set(range(3840))-set(piv)=={60*31+53}
    print("Initial linear system: 3840 variables, rank 3839, free coordinate (31,53).")

if __name__=="__main__":
    checks()
    bound()
