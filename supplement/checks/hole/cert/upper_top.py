"""The two-electron image at the largest spin. All entries are rational."""
from upper_low import *
from math import factorial
import verify
import numpy as np
def last(seq):
    n=len(seq)
    return {seq[:i]+seq[i+1:]:(-1)**(n-1-i)*fall(2*(n-1),r) for i,(d,r) in enumerate(seq) if d==n//3-1}
def top(n):
    return mat(va.labels(n-1,0),[last(b)for b in va.labels(n,0)],3)
def E(tau,Y):
    cols=[tuple(int(a==0)for a in tau)]
    for y in Y:
        for j in range(3):
            cols.append(tuple(fall(i,j)*y**(i-j)//factorial(j) if i>=j else 0 for i in tau))
    return sp.Matrix(cols).det()
def small(l):
    n=3*l+1;t={1:8,2:39}[l]
    B=list(verify.configurations(n,t,t))
    X=verify.exact(n,B,va.labels(n,0))
    Y=[1,2][:l]
    D=prod((b-a)**21 for a,b in combinations(Y,2))*prod(y**7 for y in Y)
    return (sp.Matrix([[E(b,Y)for b in B]])*sp.Matrix(X.tolist()))/D
def main():
    h=sp.symbols('h')
    a=small(1);b=2*(small(2)-sp.Rational(5,4)*a*gamma(7,0,0))
    print('basic',a,b)
    A={};B={}
    for l in range(1,5):
        C=sp.eye(3)
        for i in range(4,l,-1):C=gamma(3*i+2,0,0)*C
        assert C.det()!=0
        C=top(3*l+2)*C
        for i in range(l,2,-1):C=gamma(3*i+1,0,0)*C
        if l>=2:
            B[l]=b*C
            C=gamma(7,0,0)*C
        A[l]=a*C
        print(l,A[l],B.get(l))
    def fit(T,r):
        V=T[r]
        x=h-r
        Q=V+x*(T[r+1]-V)+x*(x-1)/2*(T[r+2]-2*T[r+1]+V)
        for j in T:assert Q.subs(h,j)==T[j]
        return Q
    a,b=fit(A,1),fit(B,2)
    F=sp.Matrix.vstack(a,b)
    for I in combinations(range(3),2):
        q=sp.factor(F[:,I].det())
        print('minor',I,q)
    assert sp.expand(F[:,[0,1]].det()+131110018744320*(194940*h**2+116793*h+18542))==0
if __name__=='__main__':main()

