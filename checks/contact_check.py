"""Independent planar check by the real-space derivative quadratic form.
Use only exact scalar arithmetic. Work in the unnormalized polynomial basis.
z = (x+iy)/(sqrt(2)*l_B), common Gaussian suppressed.
"""
import itertools as it
import math
import sympy as s
from functools import lru_cache
z,u=s.symbols('z u')
def orb(i):
    l,r=i
    if l==0:return z**r
    return z**r*u - s.diff(z**r,z)
def norm(i):return math.factorial(i[1])
@lru_cache(None)
def dp(p):
    a,b=map(orb,p)
    return tuple(s.Poly(s.diff(a,t)*b-s.diff(b,t)*a,z,u).terms() for t in (z,u))
@lru_cache(None)
def contact(P,Q):
    # 2 int e^(-2 |z|^2) dz^2/pi (Dz* Dz' + Dbar* Dbar')
    # factor 2 chosen to give LLL V1=1.
    return sum(v*w*s.factorial(b+c)/2**(b+c) for D,E in zip(dp(P),dp(Q))
               for (a,b),v in D for (c,d),w in E if b+c==a+d)
def basis(n):
    states=[(l,r)for l in (0,1) for r in range(8)]
    return [p for p in it.combinations(states,n)if sum(r-l for l,r in p)==n*(n-1)//2]
def H(n):
    I=basis(n)
    G=s.diag(*[math.prod(map(norm,i))for i in I])
    def entry(i,j):
        p,q=I[i],I[j]
        if n==2:return contact(p,q)
        return sum((-1)**(p.index(o)+q.index(o))*norm(o)*
                   contact(tuple(k for k in p if k!=o),tuple(k for k in q if k!=o))for o in set(p)&set(q))
    K=s.Matrix(len(I),len(I),entry)
    assert K==K.T
    return K,G
def run():
    K,G=H(3);T,B=H(2)
    assert T[0,0]==1 and B[0,0]==1
    assert T.shape==(6,6) and K.shape==(19,19)
    assert K.det(method='domain-ge')>0
    A=G.inv()*K;C=B.inv()*T
    assert A[0,0]==s.Rational(9,4)
    mu=s.Rational(9,2); w=C[0,0]/mu
    assert C**2*s.eye(6)[:,0]==mu*C[:,0] and w==s.Rational(2,9)
    f=A.inv()[0,0]; g=(A+mu*s.eye(19)).inv()[0,0]
    delta=1/((1-w)*f+w*g)-1/f
    print("dimension:",A.rows,C.rows,"det A:",A.det(method='domain-ge'))
    print("f:",f,"g:",g,"E_A:",1/f,"E_AB:",1/f+delta,"difference:",delta,float(delta))
    assert f==s.Rational(2500,531) and g==s.Rational(1568535692,9140806215)
    # Construct and verify the whole 114-component solution, including Q equations.
    a=s.eye(19)[:,0];b=s.eye(6)[:,0];h=C*b/mu
    y=s.kronecker_product(A.inv()*a,b-h)+s.kronecker_product((A+mu*s.eye(19)).inv()*a,h)
    J=s.kronecker_product(A,s.eye(6))+s.kronecker_product(s.eye(19),C)
    assert J*y == s.kronecker_product(a,b) and 1/y[0]==1/f+delta
    print("114 x 114 exact linear equations satisfied.")
    return f,g,w,mu,delta
if __name__=='__main__':run()
