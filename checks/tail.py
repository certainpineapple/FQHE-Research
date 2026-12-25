"""Rigorous, rational envelopes for the diagonal matrix element of the
connected planar five-body Schur term. m = n + 4. No numerical ED here.
The only non-scalar operations use the exact two- and three-body TK matrices.
"""
from fractions import Fraction as R
from math import comb as C, isqrt
from pathlib import Path
import csv
import sympy as s
from contact_check import H,run

def constants():
    f,g,w,mu,delta=run()
    H3,G=H(3)
    A=G.inv()*H3
    u=s.eye(19)[:,0]
    a=A.inv()*u
    b=(A+mu*s.eye(19)).inv()*u
    norm=lambda v:(v.T*G*v)[0]/G[0,0]
    e1=1/f
    e2=1/((1-w)*f+w*g)
    norms=[norm(a)/f**2,e2**2*((1-w)*norm(a)+w*norm(b)),(1-w)**(-2)]
    assert e2-e1==delta and all(1<=v<4 for v in norms)
    print('lift norms squared',*[float(q) for q in norms])
    return R(e1),R(e2),R(mu),R(4)

def root(x):
    assert x>=0
    if not x:return R(0)
    scale=1<<max(160,(x.denominator.bit_length()-x.numerator.bit_length())//2+120)
    y=R(isqrt((x.numerator*scale**2)//x.denominator)+1,scale)
    assert y*y>=x
    return y

def envelopes(n):
    # Absolute sum for one overlap, then the probability for cross-pair r<=3.
    assert n>=32
    eta=sum(C(n,l)*C(9,l)*R(2,3)**(n-l) for l in range(10))
    tau=sum(R(C(n+9,9)*C(n+9,r)**2,C(n,r))*R(7,12)**(n-r) for r in range(4))
    # Uniform bounds on ratios to the next n. Both decrease for larger n.
    assert R(2,3)*R(n+1,n+1-9)<1
    assert R(7,12)*R(n+10,n+1)*R(n+10,n+7)**2<1
    return eta,tau

def bounds(n,params):
    a,b,omega,Y=params
    eta,tau=envelopes(n)
    d=9*eta
    assert d<1
    def band(k,e):
        h=C(k,2)
        lo=max(R(0),e-2*d*root(h*e))/(1+d)**2
        hi=(e+h*omega*Y*(tau+9*(eta+root(tau))))/(1-d)
        assert 0<=lo<=e<=hi
        return lo,hi
    l5,u5=band(5,b)
    l4,u4=band(4,2*a/5)
    l3,u3=band(3,a/10)
    low,high=l5-5*u4+10*l3,u5-5*l4+10*u3
    assert low<=b-a<=high
    return eta,tau,low,high

def main():
    p=constants()
    out=Path(__file__).resolve().with_name('tail.csv')
    with out.open('w',newline='',encoding='utf-8') as file:
        wr=csv.writer(file)
        wr.writerow(['m','n','eta_bound','tau_bound','lower','upper','width'])
        for n in range(96,257):
            eta,tau,lo,hi=bounds(n,p)
            row=[n+4,n,*map(float,(eta,tau,lo,hi,hi-lo))]
            wr.writerow(row)
            if n+4 in [100,110,120,130,140,150,160,170,180,200,220,240,260]:
                print(*row)
            if n==196:assert lo>R(5787,100000) and hi<R(5788,100000)
    print('passed: monotone envelope for every m >= 200')
if __name__=='__main__':main()
