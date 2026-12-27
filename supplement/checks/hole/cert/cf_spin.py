"""Symbolic spin recurrence and independent finite exterior-algebra checks.
Raw orbitals follow Chapter 6, eq. (2). Fill layers 0 and 1 implicitly.
"""
from fractions import Fraction as Q
from collections import defaultdict
from math import comb
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from cf_coefficients import normalized
import sympy as sp
def clean(X):return {u:v for u,v in X.items() if v}
def X(m,a):
    # Push the promoted row to the end. Two holes i<j plus one fourth-layer electron p.
    return {(i,m+1,i+a):(-1)**(m-i) for i in range(m+1)}
def ladder(m,V,sign):
    q=m+1
    R=defaultdict(int)
    for (i,j,p),c in V.items():
        assert 0<=i<j<=q and 0<=p<=q+2
        # Adjacent filling of a hole moves it in the opposite direction.
        for k,h in enumerate((i,j)):
            h1=h+sign
            if h1<0 or h1>q or h1 in (i,j):continue
            x=(h1,j,p) if not k else (i,h1,p)
            R[x]+=(h1 if sign==1 else q-h1)*c
        if 0<=p-sign<=q+2:
            R[i,j,p-sign]+=(p if sign==1 else q+2-p)*c
    return clean(R)
def promote(m,b,a):
    q=m+1
    h=q-b
    return {(*sorted((s,h)),s+a):(-1)**(q-s-(s<h)) for s in range(q+1) if s!=h}
def direct(m):
    y=defaultdict(int)
    for b in range(4):
        k=Q((-1)**b*comb(3,b),comb(m+1,b))
        for z,c in promote(m,b,3-b).items():y[z]+=k*c
    return clean(y)
def verify(m):
    D=[1,m-1,m*(m-1),(m+1)*m*(m-1)]
    y=defaultdict(int)
    for b in range(4):
        a=3-b
        V=X(m,a)
        assert ladder(m,V,1)==clean({z:c*a for z,c in X(m,a-1).items()})
        for _ in range(b):V=ladder(m,V,-1)
        for z,c in V.items():y[z]+=Q((-1)**b*comb(3,b),D[b])*c
    y=clean(y)
    assert y and not ladder(m,y,1)
    assert direct(m)==y and len(y)==4*m-2
    for i,j,p in y:
        assert i+j+2-m==p
    for s in range(m+1):
        assert Q(comb(m+1,s),comb(m+3,s+3))==Q((s+1)*(s+2)*(s+3),(m+2)*(m+3)*(m+1-s))
    data=list(normalized(m))
    assert sum(row[-1] for row in data)==1
    for i,j,p,a,w,sign,probability in data:
        assert w==Q(comb(m+1,i)*comb(m+1,j),comb(m+3,p))
        assert a==comb(m+1,3)*y[(i,j,p)]
        assert probability>0 and sign*a>0
    print('m, canonical highest weight terms',m,len(y))
def main():
    m=sp.symbols('m',integer=True,positive=True)
    coef=[sp.S(1),-3/(m-1),3/(m*(m-1)),-1/(m*(m-1)*(m+1))]
    for b in range(1,4):
        assert sp.cancel((4-b)*coef[b-1]+b*(m-3+b+1)*coef[b])==0
    weight=sp.S(1)
    for b in range(3):
        more=(-1)**(b+1)*sp.binomial(3,b+1)/sp.prod((m+1-i)/(i+1) for i in range(b+1))
        assert sp.cancel((3-b)*weight+(m+1-b)*more)==0
        weight=more
    print('Symbolic cancellation of L_+ in both formulas passed.')
    for t in [4,5,6,7,12,31]:verify(t)
    print('Highest weight cross-checks passed.')
if __name__=='__main__':main()