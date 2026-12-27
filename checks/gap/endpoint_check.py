"""Independent evaluations of the one-defect formula and the old highest coefficient."""
import itertools as it
from fractions import Fraction as Q
from math import prod
import cmath
import numpy as np
from functools import lru_cache
from math import pi
def data(z,torus,q,tau):
    N=len(z)
    d={}; L={}; J={}
    if torus:
        freq=[2*r+1 for r in range(8)]
        coef=[(-1)**r*cmath.exp(1j*pi*tau*(r+.5)**2) for r in range(8)]
        norm=sum(u*w*pi for u,w in zip(coef,freq))
    for i,j in it.permutations(range(N),2):
        x=z[i]-z[j]
        if torus:
            s=sum(u*cmath.sin(w*pi*x) for u,w in zip(coef,freq))/norm
            ds=sum(u*w*pi*cmath.cos(w*pi*x) for u,w in zip(coef,freq))/norm
            dds=-sum(u*(w*pi)**2*cmath.sin(w*pi*x) for u,w in zip(coef,freq))/norm
            d[i,j]=s; J[i,j]=ds/s; L[i,j]=J[i,j]**2-dds/s
        else:
            d[i,j]=x; J[i,j]=Q(1,x); L[i,j]=Q(1,x*x)
    if torus:
        u=np.array(list(it.product(range(-6,7),repeat=2)))
        p=u@np.array([[q+1,q],[q,q+1]])
        c=1j*pi*tau*(p*u).sum(axis=1)
    def f(a,b):
        if not torus:return 1,0
        e=np.exp(c+2j*pi*(p[:,0]*a+p[:,1]*b))
        return e.sum(),(e*2j*pi*(p[:,0]-p[:,1])).sum()
    return d,J,L,f
def amplitudes(z,torus=False,q=2,tau=.11+1.15j):
    n=len(z); k=n//4
    d,J,L,f=data(z,torus,q,tau)
    def delta(A):return prod(d[i,j] for i,j in it.combinations(A,2))
    group=lambda A:sum(z[i] for i in A)
    amin=0
    U=set(range(n))
    for i in U:
        for A in it.combinations(sorted(U-{i}),k):
            B=sorted(U-{i}-set(A))
            v,der=f(2*group(A)+z[i],group(B)-group(A))
            if torus:
                M=3*sum(J[i,j] for j in A)-sum(J[i,j]for j in B)
            else:
                M=sum(J[i,j]*(Q(2)-Q(n//2,n-1)) for j in A)-Q(n//2,n-1)*sum(J[i,j]for j in B)
            amin+=delta(A)**6*delta(B)**2*prod(d[i,a]**3 for a in A)*prod(d[i,b] for b in B)*(M*v+der)
    @lru_cache(None)
    def pair(S):
        if not S:return 1
        return sum(L[S[0],S[i]]*pair(S[1:i]+S[i+1:])for i in range(1,len(S)))
    highest=0
    for B in it.combinations(range(n),n//2+int(not torus)):
        A=sorted(U-set(B))
        v,der=f(group(A),group(B))
        coef=0
        for l,i in enumerate(B):
            p=sum(J[i,j]for j in A)+( -1 if torus else 1-Q(n-1,n//2))*sum(J[i,j]for j in B if i!=j)
            coef+=pair(B[:l]+B[l+1:])*(p*v+der)
        highest+=delta(A)**2*delta(B)**2*prod(d[b,a] for a in A for b in B)*coef
    stat=delta(tuple(range(n)))**(q-1)
    return amin*stat,highest*stat
def main():
    for n in [4,8,12]:
        vals=[]
        for off in [2,5,11]:
            z=[i*i+off*i+(i%3) for i in range(n)]
            a,b=amplitudes(z)
            vals.append(a/b)
        print("sphere",n,"new/old",*vals)
        assert len(set(vals))==1 and vals[0]
    for tau in [.11+1.15j,-.22+.90j]:
        for n in [6,10]:
            q=2; F=(2*q+1)*n//2; ratios=[]; errors=[]
            for off in [1,2,3]:
                z=[((i*.317+i*i*.0173+off*.13)%1)-.5+tau*(((i*.231+i*i*.0351+off*.05)%1)-.5) for i in range(n)]
                a,b=amplitudes(z,True,q,tau)
                ratios.append(a/b)
                if off==1:
                    for step in [1,tau]:
                        h=z.copy();h[0]+=step
                        val=amplitudes(h,True,q,tau)[0]
                        ph=(-1)**(F-q-1)*(1 if step==1 else cmath.exp(-1j*pi*F*(2*z[0]+tau)))
                        errors.append(abs(val/a/ph-1))
            dev=max(abs(x/ratios[0]-1) for x in ratios)
            print("torus",n,tau,"ratio",ratios[0],"max deviation",dev,"unit shifts",errors)
            assert max([dev]+errors)<1.e-6
if __name__=='__main__':
    main()
