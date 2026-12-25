"""Check Note 188 on GF(256) tensors, and the extra class of dimension 126."""
from itertools import product, combinations
import check_semisimple126 as src
from check_semisimple126 import (
    M, mul, inv, sq, sqrt, axpy, apply, add, G, W, A, u, t, w, lam, d, ext, module
)
from check_semi_invariants import inspect


def pull(X, which, a):
    # Work in the PBW basis for inputs I. The vacuum has mask zero.
    U = [{}]
    for i in range(1,16):
        q = i & -i
        j = q.bit_length()-1
        col = apply(X[j], U[i ^ q])
        if which == 0:
            axpy(col, X[j+10][i ^ q])
        if 1 <= which <= 4 and j == ((which-1)^1):
            axpy(col, X[which-1][i ^ q])
        U.append(col)
    if which == 5:
        return [{i:1} if (i & 10).bit_count()%2 else {} for i in W]
    if which == 6:
        return [
            omega(X, a, i) for i in W]
    return U


def omega(X,a,i):
    v = apply(X[0], X[1][i])
    axpy(v,apply(X[2], X[3][i]))
    return {j:mul(c,inv[u[a]]) for j,c in v.items()}


def defect(T, ops):
    out = {}
    for axis,op in enumerate(ops):
        rows = [{} for _ in W]
        for j in W:
            for i,c in op[j].items():
                rows[i][j] = c
        for key,x in T.items():
            for j,c in rows[key[axis]].items():
                add(out, key[:axis]+(j,)+key[axis+1:], M[c][x])
    return out


def checks():
    X = {a:module(A[a], w[a]) for a in G}
    U = {(a,j):pull(X[a],j,a) for a,j in product(G,range(7))}
    count = 0
    for a,b in combinations(G,2):
        c = a ^ b
        if c < b:
            continue
        T = src.build_tensor(153,a,b,X)  # S times the actual tensor
        I = src.tensor(X[a],X[b],{(15,15):1})
        S = sqrt[mul(u[a],u[b],u[c])]
        R = T.get((15,15,0),0)
        f = mul(lam[a],t[b]) ^ mul(lam[b],t[a])
        costs = [0]+[mul(d[b],sq(x))^mul(d[a],sq(y)) for x,y in zip(w[a],w[b])]
        costs += [R,sq(f)]
        theta = [0]*5 + [1,mul(R,inv[sq(S)])]
        for j in range(7):
            Z = defect(T,[U[i,j] for i in (a,b,c)])
            axpy(Z,T,theta[j])
            axpy(Z,I,costs[j])
            assert not Z, (a,b,j,len(Z),list(Z.items())[:5])
            count += 16**3
    return count


if __name__ == "__main__":
    count = checks()
    for i in G:
        w[i] = (ext(i,(17,33,71)),0,ext(i,(5,9,13)),0)
        t[i] = 0
    count += checks()
    print("All obstruction entries:",count,flush=True)
    stats = inspect(src.check(153))
    assert stats == (3,3,5,4,0,None)
    print("Extra class: b,s,e,dim O',dim O'',mark:",stats)
