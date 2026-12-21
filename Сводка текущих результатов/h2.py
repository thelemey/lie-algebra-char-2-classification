"""Проверка формул из раздела H₂ по модулю 2. Требуется SymPy."""
from sympy import Matrix, zeros, symbols, expand, Poly
from iso import *
K=[
[0,0,0,2,4,0,32],
[0,0,2,1,8,4,16],
[0,2,0,8,0,32,64],
[2,1,8,0,32,16,0],
[4,8,0,32,0,64,0],
[0,4,32,16,64,0,0],
[32,16,64,0,0,0,0]]
A=read('results/1.json')['ad']
def row(x):return Matrix([[x>>i&1 for i in range(7)]])
V,U,E,Z,F,G,H=[Matrix.vstack(*map(row,r)) for r in K]
p,q,r,s,f,g,h,b,c,t=symbols('p q r s f g h b c t')
def red(x):
    x=expand(x)
    return Poly(x,*sorted(x.free_symbols,key=str),modulus=2).as_expr() if x.free_symbols else x%2
def sq(x):return (x*x).applyfunc(red)
D=p*V+q*U+r*E+s*Z+f*F+g*G+h*H
T=sq(Z);M=sq(U);N=sq(F)
def check():
    iso(K,A,[8,1,2,16,32,4,64])
    basis7=[V,U,E,Z,F,G,H]
    # Имена V,U,E,Z,F,G,H соответствуют V0,V1,E0,E1,F0,F1,G.
    assert sq(G)==N and sq(E)==E and sq(V)==sq(H)==sq(N)==sq(M)==zeros(7)
    assert sq(T)==T
    phi=Matrix([[1,0,b,0,b**2,b**2,b**3],[0,1,0,b,b**2,c,b*c+b**3],[0,0,1,0,0,0,b**2],[0,0,0,1,0,b,c],[0,0,0,0,1,0,0],[0,0,0,0,0,1,b],[0,0,0,0,0,0,1]])
    def op(R):return sum((u*B for u,B in zip(R,basis7)),zeros(7))
    def vanish(X):assert X.applyfunc(red)==zeros(*X.shape)
    for i in range(7):
        vanish(phi*op(phi[i,:])-basis7[i]*phi)
    weights=[-1,-1,0,0,1,1,2]
    for i in range(7):
        for j in range(7):
            for k in bits(K[i][j]):assert weights[i]+weights[j]==weights[k]
    vanish(sq(op(phi[3,:]))+T+b**2*N+b*F)
    vanish(sq(op(phi[1,:]))+M+b*b*T+(c*c+b**4)*N+b*V+b*b*Z+c*E+b**3*(G+F)+b*b*c*H)
    vanish(sq(op(phi[4,:]))+N)
    delta=p*s*(f+g)+q*r*f+p*q*h+r*s*s
    assert red(D.charpoly(t).as_expr()+t**7+(r**4+s**4+f*f*(p*p+q*q))*t**3+delta**2*t)==0
    a,d,l=symbols('a d l')
    Y=D+a*T+d*M+l*N
    eq=[a*a+a+s*s,d+q*q,l+(f+g)**2,(a+1)*p+d*f+q*s,(a+1+r)*q+d*g+p*s,d*l+f*p+g*q+r*r+r,d*h+f*q+(r+1)*s,(a+1)*f+g*s+h*q,(a+1+r)*g+f*s+h*p+l*q,f*g+(r+1)*h+l*s]
    vanish(sq(Y)+Y+sum((m*z for m,z in zip(eq,[T,M,N]+basis7)),zeros(7)))
    v,u,e,z,i,j,k=[row(1<<n) for n in range(7)]
    def test(R,x,y,m=1,fun=red):
        for mat in [R*R+R,x*R,y*R,y*op(x)+m*y]:
            assert mat.applyfunc(fun)==zeros(*mat.shape)
    test(T+M+p*V+U,u+e,v+p*u+z)
    test(T+V+r*E+(r**2+r)*(F+G+r*H),e+(r**2+r)*k,j+(r+1)*k)
    test(p*T+E+Z,e+z,v+p*u,p,lambda x:Poly(x,p,modulus=2).rem(Poly(p*p+p+1,p,modulus=2)).as_expr())
    test(T+g*G+g*g*N,e+g*j,k)
    test(T+E+h*H,e+h*k,j)
    R=E+g*G+g*g*N+h*H
    vanish(R*R+R)
    J=Matrix.vstack(v+h*j,e+g*j+h*k,i+g*k)
    vanish(J*R)
    vanish(J[0,:]*op(J[2,:])+J[1,:])
    vanish(J*op(J[1,:]))
    vanish(sq(op(J[1,:]))+R)
    for b0 in (0,1):
        a0=R.subs({g:b0,h:0})
        assert len(basis(pack([int(z) for z in a0.row(i)],1) for i in range(7)))==4
    print("M01 / H2 OK")
if __name__=="__main__":check()
