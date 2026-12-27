"""Two separated four-electron defects and the six-particle source.
Use only labelled real or elliptic coordinates. Include statistics and boundary factors.
"""
from itertools import combinations,permutations,product
from math import prod,pi
from fractions import Fraction as Q
from functools import lru_cache
import numpy as np
import cmath
def mat(z,tau):
    if tau:
        freq=np.arange(1,18,2)*pi
        coef=np.exp(1j*pi*tau*(freq/(2*pi))**2)*(-1.)**np.arange(len(freq))
        coef=coef/(coef@freq)
    d={}; J={}; L={}
    for i,j in permutations(range(len(z)),2):
        r=z[i]-z[j]
        if tau:
            s=np.sin(r*freq)*coef
            v=s.sum(); u=(np.cos(r*freq)*coef)@freq
            d[i,j]=v; J[i,j]=u/v; L[i,j]=(u/v)**2+(s@freq**2)/v
        else:
            d[i,j]=r; J[i,j]=Q(1,r);L[i,j]=Q(1,r**2)
    return d,J,L
@lru_cache(None)
def fourier(tau,q):
    u=np.array(list(product(range(-6,7),repeat=2)))
    p=u@np.array([[q+1,q],[q,q+1]])
    c=1j*pi*tau*((p*u).sum(axis=1))
    return p,c,2j*pi*(p[:,0]-p[:,1])
def theta(a,b,q,tau):
    if not tau:return 1,0,0
    p,c,m=fourier(tau,q)
    v=np.exp(c+2j*pi*(p[:,0]*a+p[:,1]*b))
    return v.sum(),v@m,v@(m*m)
def amp(z,q=2,tau=None,trial=True):
    n=len(z)//2
    D=2*q+1
    k=(n+int(not tau))//2
    d,J,L=mat(z,tau)
    delta=lambda S:prod(d[j,i] for i,j in combinations(S,2))
    U=set(range(2*n)); v=0
    if tau:a,b,r,s=3,-1,1,2
    else:
        b=-Q(n,2*n-1);a=b+2;r=b+1;s=r
    for pair in (combinations(range(2*n),2) if trial else [()]):
        rem=sorted(U-set(pair))
        for A in combinations(rem,k-int(trial)):
            B=sorted(U-set(A)-set(pair))
            u=sum(z[i] for i in A)
            f,df,ddf=theta(2*u+sum(z[i] for i in pair),sum(z[i] for i in B)-u,q,tau)
            g=delta(A)**6*delta(B)**2
            if not trial:
                v+=g*f;continue
            i,j=pair
            def p(i,j):return a*sum(J[i,h] for h in A)+b*sum(J[i,h] for h in B)+r*J[i,j]
            u=p(i,j);w=p(j,i)
            g*=d[i,j]**2*prod(d[l,h]**3 for l in pair for h in A)*prod(d[l,h] for l in pair for h in B)
            v+=g*((u*w+s*L[i,j])*f+(u+w)*df+ddf)
    return v,delta(list(range(2*n)))**(q-1)
def checklocal():
    import sympy as sp
    t,b=sp.symbols('t b')
    for N in [4,6]:
        U=set(range(N))
        # Evaluate leading term divided by Vandermonde at (0,t,1,1+t,2,2+t).
        z=[i//2+t*(i%2) for i in range(N)]
        delta=lambda S:prod(z[j]-z[i] for i,j in combinations(S,2))
        g=0
        for R in combinations(range(N),N//2-1):
            for a in sorted(U-set(R)):
                B=sorted(U-{a}-set(R))
                v=delta(R)**2*delta(B)**2*prod((z[l]-z[a])**3 for l in R)*prod(z[l]-z[h] for l in R for h in B)
                for i in R:
                    v*=((b+2)/(z[i]-z[a])+b*sum(1/(z[i]-z[h]) for h in B)+(b+1)*sum(1/(z[i]-z[h]) for h in R if i!=h))
                g+=sp.cancel(v)
        # The mutual extra L term carries no simple pole at r,B. Its paired value is zero.
        k=sp.factor(sp.limit(g,t,0)/delta(range(0,N,2)).subs(t,0)**6)
        print('local',N,'amplitude',k,flush=True)
        assert sp.simplify(k-(8*b if N==4 else -24*b**2))==0
def exactcandidate(z):
    # Check sphere covariance under z -> -1/z.
    N=len(z); q=2; F=5*(N//2)-4
    a,b=amp(z);c,d=amp([-Q(1,t) for t in z])
    assert a*b and a*b==prod(t**F for t in z)*c*d
    print('sphere N',N,'inversion exact',flush=True)
def count(z,groups,trial,tau,q):
    """Take leading coefficients after dividing statistics with symmetric leading degrees."""
    def g(h):
        w=[];k=0
        for x,G,s in groups:
            w.extend(x+h*l for l in G)
            k+=s
        w.extend(z)
        a,_=amp(w,q,tau,trial)
        return a/h**k
    return sum(g(.002*cmath.exp(2j*pi*j/16)) for j in range(16))/16
def loop(q,tau,N):
    n=N//2; F=(2*q+1)*n-(0 if tau else q+2)
    z0=[(.119+.31917*i)%1-.5+(tau or .98j)*((.156+.22213*i)%1-.5) for i in range(N)]
    if tau:
        a,b=amp(z0,q,tau)
        err=[]
        for w in [1,tau]:
            z=z0.copy();z[0]+=w
            c,d=amp(z,q,tau)
            ph=(-1)**(F-q-1)*(1 if w==1 else cmath.exp(-1j*pi*F*(2*z0[0]+tau)))
            err.append(abs(c*d/(a*b*ph)-1))
        print('torus N',N,'periods',err,flush=True)
        assert max(err)<1e-6
    else:return
    # Two generic shapes with 4 distinct points. Extract A4 by approximate paired coordinates.
    x,y=.133+.15j,-.14-.27j
    z=z0[8:];p=-1
    u=1.e-5
    G4=[0,u,1,1+u]
    G6=[0,1,2,3,4,5]
    delta=lambda S:prod(j-i for i,j in combinations(S,2))
    c6=sum(delta(A)**6*delta(sorted(set(G6)-set(A)))**2 for A in combinations(G6,2))
    T=count(z,[(x,G4,6),(y,G4,6)],True,tau,q)
    shift=(x-y)/n
    P=count([t+shift for t in z],[(x+shift,[0,1],0),(y+shift,G6,18)],False,tau,q)
    E=mat([x,y]+z,tau)[0]
    # No outer statistical power was included in count(). Symmetric parts differ by 3,-3 and 6.
    expected=-64*p*p/(2*c6)*E[1,0]**6*prod((E[i,0]/E[i,1])**3 for i in range(2,len(z)+2))
    ratio=T/(P*expected)
    print('two separated contacts N',N,'ratio',ratio,flush=True)
    assert abs(ratio-1)<2e-7
if __name__=='__main__':
    checklocal()
    for n in [10,14]:exactcandidate([i*i+2*i+2 for i in range(n)])
    for q,tau,n in [(2,.13+1.07j,12),(4,-.12+.97j,12)]:loop(q,tau,n)
