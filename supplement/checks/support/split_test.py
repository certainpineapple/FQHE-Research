"""Sanity checks for the analytic split lemma. Standard Python."""
from itertools import combinations,product
from functools import cache
from collections import Counter
from math import comb
from fractions import Fraction
from counts import M

def upper(X,m,strict):
    k=len(X)
    return all(sum(X[-i:])+int(strict)<=i*m+6*(k*i-i*(i+1)//2) for i in range(1,k+1))

def low(X):
    return all(sum(X[:i])>6*M(i)-i for i in range(1,len(X)+1))

@cache
def subspace(k,h,strict=False,T=False):
    if not k:return {0:1}
    cap=h+6*(k-1)-int(strict)
    out=Counter(sum(X) for X in combinations(range(cap+1),k)
                if upper(X,h,strict) and (not T or low(X)))
    # D_4 has one condition per degree, with nonzero coefficient on each monomial.
    if k==4:
        for t in out:out[t]-=1
    return +out

def recurrence(k,h,strict):
    out=Counter()
    for a in range(k+1):
        b=k-a
        for u,p in subspace(a,h-1).items():
            for v,q in subspace(b,0,strict,True).items():
                out[u+v+(6*a+h)*b]+=p*q
    return +out

def check8(k,F,h):
    out=Counter()
    for a in range(k+1):
        b=k-a
        for u,p in subspace(a,h).items():
            for v,q in subspace(b,F-6*(k-1)-h,True).items():
                out[u+F*b-v]+=p*q
    target=Counter(sum(X) for X in combinations(range(F+1),k))
    if k==4:
        for t in target:target[t]-=1
    assert +target==+out,(k,F,h)

def grade(x,h):
    k=len(x)
    return max(((sum(x[k-i:])-h*i-6*(k*i-i*(i+1)//2),-i) for i in range(k+1)))

def transfers():
    chk=0
    for h in (0,1,Fraction(1,2)):
        for a,b in ((1,1),(1,2),(2,1),(2,2)):
            for x in combinations(range(8),a):
                if not upper(x,h,False):continue
                for y in combinations(range(10),b):
                    if not all(sum(y[:i])>i*h+6*M(i) for i in range(1,b+1)):continue
                    target=x+tuple(v+6*a for v in y)
                    g=grade(target,h)
                    assert g==(sum(y)-b*h-6*M(b),-b)
                    for moves in product(range(7),repeat=a*b):
                        z=list(target)
                        for j,d in enumerate(moves):
                            z[j//b]+=d
                            z[a+j%b]-=d
                        if len(set(z))<a+b:continue
                        chk+=1
                        t=grade(sorted(z),h)
                        assert t<=g and ((t==g)==(not any(moves)))
    print("transfer tests",chk,flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("run without -O")
    for k in range(1,5):
        for h in range(6):
            for strict in (False,True):
                assert subspace(k,h,strict)==recurrence(k,h,strict)
        for F in range(max(6*(k-1)-1,0),6*(k-1)+5):
            for h in range(-1,F-6*(k-1)+1):
                check8(k,F,h)
        print("verified both recurrences and both boundaries",k,flush=True)
    transfers()
