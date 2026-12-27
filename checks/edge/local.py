"""Exact six-body algebra. No orbital truncation. Python >=3.10."""
from math import prod
from itertools import combinations,permutations
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict
from pathlib import Path
import sys
if not __debug__: raise RuntimeError('enable assertions')
def vand(z):return prod(b-a for a,b in combinations(z,2))
def poly(t,b,z,R=2):
    @lru_cache(None)
    def wick(left,B):
        if not left:return Q(1)
        i=left[0]
        j1=sum(((1-R) if j in B else 1)*Q(1,z[i]-z[j]) for j in range(6) if j!=i)
        return j1*wick(left[1:],B)+(t-3+R**2)*sum(Q(1,(z[i]-z[j])**2)*wick(left[1:k]+left[k+1:],B) for k,j in enumerate(left)if k)
    v=0
    for B in combinations(range(6),b):
        A=tuple(i for i in range(6)if i not in B)
        s=(-1)**sum(a>i for a in A for i in B)
        v+=s*vand([z[j] for j in A])*vand([z[j] for j in B])*wick(B,B)
    return v*vand(z)
# Expand P in the 3-dimensional space of 18th degree translation invariant
# symmetric polynomials with the necessary clustering prefix bounds.
def inspect():
    from finite import basis,translation,vectors,delta
    B=basis(6,18,18);p=translation(B)
    assert len(B)==74 and len(B)-len(p)==3
    tt=[{B[i]:u for i,u in x.items()} for x in vectors(B,p)]
    def read(u,m):return u.get(tuple(sorted(m)),0)
    def coordinates(u):
        def E(r,x,y):return sum(read(u,(0,0,l,r-l,x,y)) for l in range(r+1))
        c=sum(E(6,i,12-i) for i in range(13))
        b=E(6,5,7);a=E(12,2,4)-b*Q(1,4)
        def coef(ind):return sum(u.get(m,0)*v for m,v in delta(ind).items())
        A=coef((0,1,4,7,9,12));B1=coef((0,1,4,7,10,11));C=coef((0,1,5,6,10,11))
        assert (A,B1+3*A,C+3*B1-12*A)==(-b*Q(1,4),a+b*Q(1,4),c)
        return a,b,c
    L=[coordinates(x) for x in tt]
    points=[(0,1,2,3,4,t) for t in [5,6,11,18]]+[(0,1,2,5,7,13),(0,1,3,7,16,19)]
    @lru_cache(None)
    def uniq(m):return set(permutations(m))
    def at(u,z):
        return sum(v*sum(prod(zz**r for zz,r in zip(z,q))for q in uniq(m)) for m,v in u.items())
    M=[[at(u,z) for u in tt] for z in points]
    def solve(y):
        T=[list(map(Q,a))+[Q(b)] for a,b in zip(M,y)]
        for i in range(3):
            j=next(j for j in range(i,len(T)) if T[j][i])
            T[i],T[j]=T[j],T[i]
            T[i]=[x/T[i][i] for x in T[i]]
            for j in range(len(T)):
                if j!=i:T[j]=[x-T[j][i]*v for x,v in zip(T[j],T[i])]
        assert all(not any(q) for q in T[3:])
        return [sum(T[i][-1]*L[i][j] for i in range(3)) for j in range(3)]
    for b in [3,4]:
        v=[]
        for t in [0,1,2,3,Q(7,2),Q(2,3)]:
            a,u,c=solve([poly(t,b,z)for z in points])
            assert 4*(3*t-2)*a+(2-t)*u+t*t*c==0
            X=-8*a+2*u; Y=12*a-u
            print('b=%s t=%s (a,b,c)=(%s,%s,%s) (X,Y,C)=(%s,%s,%s)'%(b,t,a,u,c,X,Y,c))
            v.append((a,u,c))
        assert v[0][0]==v[0][1]==0
        for R in [0,1,2,3,4,Q(9,5)]:
            for t in [0,1,2,Q(7,2)]:
                got=tuple(solve([poly(t,b,z,R)for z in points]))
                target=(t,4*t,-8) if b==3 else (t*(t+1)+3*(R-2)*t,4*t+12*(R-2)*t,-12*(t+2*R-4))
                assert got==target,(b,t,R,got,target)
        print('checked polynomial in R of degree <= 4 and in t of degree <= 2, b=',b)
if __name__=='__main__':
    inspect()
