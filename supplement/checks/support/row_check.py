"""Exact tests of the meromorphic row constructions. Python standard library.
The Vandermonde is differentiated via an independent multiaffine expansion.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
from charged_check import multiply

if not __debug__:
    raise SystemExit('Enable assertions')


def jet_delta(z,r):
    # Coefficients in epsilon_i^2=0. No derivatives of log or matchings here.
    A=[0]*(1<<r)
    A[0]=1
    for i,j in combinations(range(len(z)),2):
        a=z[i]-z[j]
        for _ in (1,2):
            B=[a*x for x in A]
            for k,u in enumerate(A):
                if i<r and not (k>>i&1):
                    B[k|1<<i]+=u
                if j<r and not (k>>j&1):
                    B[k|1<<j]-=u
            A=B
    return A


def compare(z,p):
    r=len(p)
    S=(1<<r)-1
    A=jet_delta(z,r)
    V=[2*sum(F(1,y-a) for j,y in enumerate(z) if i!=j) for i,a in enumerate(p)]
    D=[2*sum(F(1,z[i]-y) for j,y in enumerate(z) if i!=j) for i in range(r)]
    def w(i,j):
        return -2*(F(1,(z[j]-p[i])**2)+F(1,(z[i]-p[j])**2)-F(1,(p[i]-p[j])**2))
    def bits(s):
        return [i for i in range(r) if s>>i&1]
    @lru_cache(None)
    def raw(s,der=0):
        # Direct expansion of L_S, contracted with mixed derivatives of Delta^2.
        if not s:
            return F(A[der])
        i,*others=bits(s)
        t=s^(1<<i)
        ans=raw(t,der|(1<<i))+V[i]*raw(t,der)
        for j in others:
            ans+=w(i,j)*raw(t^(1<<j),der)
        return ans
    @lru_cache(None)
    def grouped(s):
        # Independent pairing formula after taking Delta^2 outside.
        if not s:
            return F(A[0])
        i,*others=bits(s)
        t=s^(1<<i)
        ans=(D[i]+V[i])*grouped(t)
        for j in others:
            ans+=(w(i,j)+F(2,(z[i]-z[j])**2))*grouped(t^(1<<j))
        return ans
    assert raw(S)==grouped(S)
    if any(z[i]==p[i] for i in range(r)):
        assert raw(S)==0
    for i in range(r):
        # First T_i applied before normal-order expansion, then add (10).
        t=S^(1<<i)
        comp=raw(t,1<<i)+V[i]*raw(t)
        corr=F(0)
        for j in bits(t):
            q=raw(t^(1<<j))
            comp-=F(2,(z[j]-p[i])**2)*q
            corr-=2*(F(1,(z[i]-p[j])**2)-F(1,(p[i]-p[j])**2))*q
        assert raw(S)==comp+corr


def row_action():
    # Actual Laurent coefficients of Z_p and R_p acting on t^b.
    n=0
    for a,b,c,d,e in product(range(-2,3),repeat=5):
        # a_0=a, a_1=b+c*t, a_2=d*t+e*t*t
        co=[[a],[b,c],[0,d,e]]
        x,y=b-2*d,a-c+2*e
        for j in range(5):
            out={}
            for r,f in enumerate(co):
                for i,v in enumerate(f):
                    m=j-1-r+i
                    out[m]=out.get(m,0)+v*prod(j-1-z for z in range(r))
            actual={k:v for k,v in out.items() if k<0 and v}
            want={j-2:x*(j-1),j-1:y}
            assert actual=={k:v for k,v in want.items() if k<0 and v}
            # R_p on t^(j+1) has principal part (j+1)Z_p(t^j);
            # its removed third-order row is regular.
            want={j-2:(j+1)*x*(j-1),j-1:(j+1)*y}
            assert {k:v*(j+1) for k,v in actual.items()}=={k:v for k,v in want.items() if k<0 and v}
            n+=1
    print('Laurent actions',n)


def tests():
    n=regular=slots=0
    for r in range(1,7):
        p=[3*i+1 for i in range(r)]
        for extra in (1,2,4):
            zz=[-4*k-3 for k in range(r+extra)]
            for mask in range(1<<r):
                z=[p[i] if i<r and mask>>i&1 else y for i,y in enumerate(zz)]
                compare(z,p)
                n+=1
                regular+=int(bool(mask))
    for h in range(1,25):
        for m in range(2*h+6, 2*h+106,3):
            n0=min((m-2*h-6)//5,h//4)
            ans=sum(comb(n0,r)*comb(3*m-3*r,h-2*r) for r in range(n0+1))
            assert F(ans,comb(3*m,h)) >= (1+F(h*h,54*m*m))**n0
            b=(m-2*h-6)//10
            assert m+2*b>=2*(h+6*b)+6
            assert F(comb(3*m-2,h-1),comb(3*m,h))==F(h*(3*m-h),3*m*(3*m-1))
            slots+=1
    print('operator identities / simultaneous pole restrictions / bounds',n,regular,slots)


if __name__=='__main__':
    row_action()
    tests()
    print('All checks passed.')

