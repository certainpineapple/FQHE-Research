"""Read the projected determinant by direct summation before taking cluster limits.
No recurrence in electron number enters the evaluator. Complex Fourier sums, float64.
"""
from itertools import combinations,permutations,product
from functools import lru_cache
from math import pi,prod
import numpy as np
import cmath
def ef(tau):
    freq=np.arange(1,18,2)*pi
    coef=np.exp(1j*pi*tau*(freq/(2*pi))**2)*(-1.)**np.arange(len(freq))
    coef=coef/(coef@freq)
    def trip(z):
        s=np.sin(z*freq)*coef
        v=s.sum(); u=(np.cos(z*freq)*coef)@freq
        return v,u/v,(u/v)**2+(s@freq**2)/v
    return trip
def evaluate(z,q,tau,drop=None,coset=(0,0)):
    # Evaluate Y_0,Y_1 (or the scalar R_j), without the common statistical power.
    N=len(z); n=N//2; ix=set(range(N))
    E=ef(tau); d={};J={};L={}
    for i,j in permutations(range(N),2): d[i,j],J[i,j],L[i,j]=E(z[i]-z[j])
    def delta(C):return prod(d[j,i] for i,j in combinations(C,2))
    u=np.array(list(product(range(-8,9),repeat=2)))
    kinv=np.eye(2)-q/(2*q+1)*np.ones((2,2))
    p=u@np.array([[q+1,q],[q,q+1]])+np.array(coset)
    c=1j*pi*tau*((p@kinv)*p).sum(axis=1)
    pm=2j*pi*(p[:,0]-p[:,1])
    total=0j; tangent=0j
    for B in combinations(range(N),n):
        if drop is not None and drop not in B:continue
        A=sorted(ix-set(B))
        g=delta(A)**2*delta(B)**2*prod(d[b,a] for a in A for b in B)
        jf={i:sum(J[i,a] for a in A)-sum(J[i,b] for b in B if b!=i)+pm for i in B if i!=drop}
        @lru_cache(None)
        def match(C):
            if not C:return 1.,0.
            i=C[0]
            p0,p1=match(C[1:])
            v0=p0*jf[i]; v1=p1*jf[i]
            for k,b in enumerate(C[1:],start=1):
                a0,a1=match(C[1:k]+C[k+1:])
                v0+=L[i,b]*a0
                v1+=L[i,b]*(a1+a0)
            return v0,v1
        y0,y1=match(tuple(i for i in B if i!=drop))
        ff=np.exp(c+2j*pi*(p[:,0]*sum(z[i] for i in A)+p[:,1]*sum(z[i] for i in B)))
        total+=g*(ff@y0);tangent+=g*np.sum(ff*y1)
    return delta(list(range(N)))**(q-1)*np.array([total,tangent])
def coeff(f,j,rad=.007,pts=12):
    return sum(f(h)/h**j for h in [rad*cmath.exp(2j*pi*k/pts) for k in range(pts)])/pts
def test(N,q,tau,cs):
    d=2*q+1; n=N//2
    rng=np.random.default_rng(729+N)
    z=[(.082+.319*i+.031*rng.random())%1-.5+tau*((.187+.149*i+.01*rng.random())%1-.5) for i in range(N+3)]
    E=ef(tau)
    def Y(x,j=None): return evaluate(x,q,tau,j,cs)
    P,Q=Y(z[:N]); lhs=0
    for i in range(N):
        Z=Y(z[:N],i)[0]
        J=sum(E(z[i]-z[j])[1] for j in range(N) if j!=i)
        derivative=coeff(lambda h:Y([z[j]+h*(2/N-2*int(j==i)) for j in range(N)],i)[0],1,rad=.003,pts=10)
        lhs+=derivative+d*J*Z
    diff=abs(lhs/(n*P+2*Q)-1)
    y=z[:N-1]
    w=z[N+1]
    def G(y):return prod(E(x)[0]**d for x in y)
    def z3(w,y,pair=False):
        def three(h):
            group=[w-h,w,w+2*h]
            pref=[0,h] if pair else []
            t=Y(pref+group+y)[1]
            return t/((6*h**3)**(q-1)*7*h*h*(h**(q-1) if pair else 1))
        # 7=sum_a prod_{b!=a}(z_b-z_a) for offsets (-1,0,2)
        return coeff(three,0,rad=.004,pts=16)
    trip=abs(z3(0,y)/((-1)**n*G(y)*Y([0]+y,0)[0])-1)
    y=y[:N-3]
    pair=abs(z3(w,y,True)/(2*(-1)**n*G(y+[w,w,w])*z3(w,y))-1)
    periodic=[]
    for i in [0,1]:
        a=Y(z[:N],0)[0]
        for step in [1,tau]:
            h=z[:N];h[i]+=step;F=n*d
            phase=(-1)**(F-q-1)*(1 if step==1 else cmath.exp(-1j*pi*F*(2*z[i]+tau)))
            periodic.append(abs(Y(h,0)[0]/phase/a-1))
    print('N,q,tau,coset',N,q,tau,cs,'derivative, triple, pair+triple, R shifts',diff,trip,pair,max(periodic),flush=True)
    assert max(diff,trip,pair,*periodic)<1.e-6
if __name__=='__main__':
    for args in [(6,2,.11+1.13j,(0,0)),(8,2,-.22+.93j,(1,0)),(6,4,-.15+1.09j,(1,1)),(8,4,.24+.93j,(0,1))]:
        test(*args)
