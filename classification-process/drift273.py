"""Mixed products with a moving square on the negative 60-section. Python >= 3.9.
Read with Notes 272-273. Every check is a polynomial identity over GF(8).
"""
from functools import lru_cache
from twist270 import models, tables, W, I, mul, inv, cyclic, verify, push, check, zero
from model124 import combine, add
from up272 import drifts

T,R,X,s,d=models('minus')
basic=tables('minus')
# A record at [i,j][u][v] is (output,p,q,r,h,coefficient) for
# a^p b^q (a+b)^r (a*U_b+b*U_a)^h.  p+q+r=-3h.
extra=[
 {(0,0):[(62,0,-3,-4,2)], (0,1):[(27,0,-2,-5,1)], (1,0):[(62,0,-3,-5,2)]},
 {(0,0):[(52,8,-2,-4,5),(61,9,-2,-4,5)], (0,1):[(47,2,-2,-4,7),(49,4,-2,-4,7)]}
]
@lru_cache(None)
def simplify(L):
    # Homogeneous in a,b. Set b=1 after taking out common powers.
    if len(L)==1:return L
    m,n,r=map(min,list(zip(*L))[:3])
    h=sum(L[0][:3])
    f=0
    for i,j,k,c in L:
        assert i+j+k==h
        q=c<<(3*(i-m))
        for _ in range(k-r):q^=q<<3
        f^=q
    if not f:return ()
    while not f&7:
        f>>=3
        m+=1
    while f>7:
        g=0
        z=f>>3
        while z:
            g^=z
            z>>=3
        if f!=g^(g<<3):break
        f=g
        r+=1
    return tuple((m+j,h-m-j-r,r,(f>>(3*j))&7) for j in range((f.bit_length()+2)//3)
                 if (f>>(3*j))&7)

def action(E):
    # Terms for R(g_b T(U_b/b)x) and similarly at c with U_a=0.
    H={}
    for i in [0,1]:
        for x in I:
            H[i,x]=[[(k,0,s[x],c)for k,c in col.items()]for col in R[i][x]]
            for y,v in E[x].items():
                assert s[y]==s[x]-1
                for j,col in enumerate(R[i][y]):
                    H[i,x][j].extend((k,1,s[x]-2,mul[v][c])for k,c in col.items())
    return H

def transfer(H,B,i,j,x,u,v):
    # R_c(x) B(u,v) + B(u,R_b(x)v)
    w={}
    for l,p,q,r,h,t in B[u][v]:
        for k,g,e,c in H[i^j,x][l]:
            push(w,(k,g+h),(p-g,q,r+e,mul[t][c]))
    for l,g,e,c in H[j,x][v]:
        for k,p,q,r,h,t in B[u][l]:
            push(w,(k,g+h),(p-g,q+e,r,mul[t][c]))
    return w

def generate(H,mode,i,j):
    B=[[[]for _ in W]for _ in W]
    for v in W:
        B[0][v]=[(k,p,q,r,0,t)for k,p,q,r,t in basic[i,j][0][v]]
    for v,k,q,r,t in extra[mode].get((i,j),[]):
        B[0][v].append((k,-3-q-r,q,r,1,t))
    seen=[0]
    for u in seen:
        for x in range(1,22):
            y=R[i][x][u]
            tail=[l for l in y if l not in seen]
            if len(tail)!=1:continue
            l=tail[0]
            seen.append(l)
            for v in W:
                w=transfer(H,B,i,j,x,u,v)
                for m,f in y.items():
                    if m==l:continue
                    for k,p,q,r,h,t in B[m][v]:
                        push(w,(k,h),(p+s[x],q,r,mul[f][t]))
                for (k,h),L in w.items():
                    for p,q,r,t in simplify(tuple(L)):
                        assert p+q+r==s[x]-3*h
                        B[l][v].append((k,p-s[x],q,r,h,mul[t][inv[y[l]]]))
    assert len(seen)==64
    return B

def equiv(H,B,i,j):
    for x in I:
        for u in W:
            for v in W:
                w=transfer(H,B,i,j,x,u,v)
                for m,f in R[i][x][u].items():
                    for k,p,q,r,h,t in B[m][v]:
                        push(w,(k,h),(p+s[x],q,r,mul[f][t]))
                check(w)
    print("equivariant",i,j)

def symmetry(P):
    for (i,j),B in P.items():
        for u in W:
            for v in W:
                w={}
                for k,p,q,r,h,t in B[u][v]:
                    push(w,(k,h),(p,q,r,t))
                for k,p,q,r,h,t in P[j,i][v][u]:
                    push(w,(k,h),(q,p,r,t))
                check(w)
    print("symmetry OK")

def nested(w,P,i,j,u,v,k):
    for l,p,q,r,h,t in P[i,j][v][k]:
        for m,f,g,e,a,z in P[i,i^j][u][l]:
            push(w,(m,h+a),(p+f,q+e,r+g,mul[t][z]))

def one(w,H,i,j,k,col):
    for l,u in col.items():
        for m,h,e,t in H[j,l][k]:
            push(w,(m,h),(-s[l]-h,e,0,mul[mul[d[i]][u]][t]))

def repeat(H,P,i,j):
    for v in W:
        for k in W:
            w={}
            nested(w,P,i,j,0,v,k)
            nested(w,P,i,j,v,0,k)
            one(w,H,i,j,k,X[i][0][v])
            check(w)

def dependent(E,P,i,j):
    for v in W:
        for k in W:
            w={}
            for l,p,q,r,h,t in P[i,j][0][v]:
                for m,u in X[i^j][k][l].items():
                    f=mul[mul[d[i^j]][t]][u]
                    push(w,(m,h),(p,q,r-s[m],f))
                    for y,c in E[m].items():
                        push(w,(y,h+1),(p-1,q,r-s[m]-1,mul[f][c]))
            for l,p,q,r,h,t in P[j,i^j][v][k]:
                for m,u in X[i][0][l].items():
                    push(w,(m,h),(r-s[m],p,q,mul[mul[d[i]][t]][u]))
            for l,p,q,r,h,t in P[i^j,i][k][0]:
                for m,u in X[j][v][l].items():
                    f=mul[mul[d[j]][t]][u]
                    push(w,(m,h),(q,r-s[m],p,f))
                    for y,c in E[m].items():
                        push(w,(y,h+1),(q-1,r-s[m]-1,p,mul[f][c]))
            check(w)

def run(mode):
    E=drifts()[mode]
    H=action(E)
    P={ij:generate(H,mode,*ij) for ij in basic}
    for ij,B in P.items():
        print(ij, "max determinant degree",max(y[4]for row in B for col in row for y in col))
    symmetry(P)
    for (i,j),B in P.items():
        equiv(H,B,i,j)
        repeat(H,P,i,j)
        dependent(E,P,i,j)
        print("local Jacobi",i,j)
    return P
if __name__=="__main__":
    for mode in [0,1]:run(mode)
