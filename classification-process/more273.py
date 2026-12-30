"""Squares, external characters and Jacobi in arbitrary rank. Requires drift273."""
from drift273 import *
from auto272 import coords

def square(H,P,sq,i,j,mode):
    ell=coords(i)
    for u in W:
        for v in W:
            w={}
            nested(w,P,i,j,u,u,v)
            one(w,H,i,j,v,sq[i][60+u])
            # Base defect d_i*ell59(w)^2*(b^2/a^2+b/a)
            y=ell[4].get(u+60,0)
            if y:
                t=mul[d[i]][mul[y][y]]
                push(w,(v,0),(-2,2,0,t))
                push(w,(v,0),(-1,1,0,t))
            y=ell[0 if mode==0 else 3].get(u+60,0)
            if y:
                t=mul[d[i]][mul[y][y]]
                if mode==1:t=mul[t][7]
                h=2-mode
                push(w,(v,h),(-3*h,0,0,t))
            check(w)

def independent(P,i,j,k):
    # Direct expansion of each determinant D(x,y) = x U_y + y U_x.
    # U_a=0, U_b and U_c independent. The linear forms in a,b,c
    # are encoded by their nonzero bit masks.
    @lru_cache(None)
    def det(x,y,h):
        if not h:return [(0,0,(0,)*7)]
        r=[]
        for t in (2,4):
            z=(x if y&t else 0)^(y if x&t else 0)
            if not z:continue
            for b,c,p in det(x,y,h-1):
                q=list(p);q[z-1]+=1
                r.append((b+(t==2),c+(t==4),tuple(q)))
        return r
    for v in W:
        for u in W:
            w={}
            L=[(0,1,i),(v,2,j),(u,4,k)]
            for _ in range(3):
                (m,a,r),(n,b,s0),(o,c,t0)=L
                for l,f,g,e,h,t in P[r,s0][m][n]:
                    for y,p,q,z,d0,jj in P[r^s0,t0][l][o]:
                        exp=[0]*7
                        exp[a-1],exp[b-1],exp[c-1]=f,g,q
                        exp[(a^b)-1],exp[6]=e+p,z
                        for h1,h2,p1 in det(a,b,h):
                            for h3,h4,p2 in det(a^b,c,d0):
                                powers=tuple(x+y1+y2 for x,y1,y2 in zip(exp,p1,p2))
                                push(w,(y,h1+h3,h2+h4),powers+(mul[t][jj],))
                L=L[1:]+L[:1]
            check(w)
    print("independent",i,j,k)

def alltests(mode):
    E=drifts()[mode]
    H=action(E)
    P={ij:generate(H,mode,*ij) for ij in basic}
    sq=[verify(V)for V in T]
    for i,j in P:
        square(H,P,sq,i,j,mode)
    print("squares OK",mode)
    for i,j,k in [(0,0,0),(0,0,1),(0,1,1),(1,1,1)]:independent(P,i,j,k)
if __name__=="__main__":
    for mode in [0,1]:alltests(mode)
