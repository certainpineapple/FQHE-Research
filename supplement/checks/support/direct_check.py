"""Tests of the direct grouping bound and the auxiliary binary-form lemma."""
from math import comb
from itertools import combinations_with_replacement as multisets
from functools import cache
from mark_check import power,rank
from readout import P
if not __debug__:
    raise SystemExit('Assertions must be enabled.')

def triples(n):
    for a in range(n+1):
        for b in range(n-a+1):
            yield a,b,n-a-b

def numbers(G,a):
    m=min(G)
    b=max(G[1:])
    k=sum(a)
    j=sum(G)-k
    assert 2*m>=3*k+b
    eps=[y-m for y in G]
    v=m-k
    y=[g-x-v for g,x in zip(G,a)]
    t=a[0]+min(eps[1:])
    q=[y[0],v-y[1]-y[2]+t,y[1]-t,y[2]-t,t]
    assert min(q)>=0 and q[1]==2*m-2*k-b>=k
    assert q[2]>=a[2] and q[3]>=a[1]
    assert sum(q[1:])==v
    addends=[(1,0,0),(1,1,1),(1,2,1),(1,1,2),(1,2,2)]
    for i in range(3):
        weight=sum(q0*f[i] for q0,f in zip(q,addends))
        assert weight==G[i]-a[i]
        exp=sum(q0*(2*sum(f)+f[i]) for q0,f in zip(q,addends))
        assert exp==2*j+weight and y[i]>=k-a[i]
    assert sum(e*f for e,f in zip(q,(2,7,9,9,11)))==2*j+v

def check_counts():
    count=0
    for k in range(1,23):
        for d in [(-2,0,1),(-2,-1,2),(-3,0,2),(-3,1,1)]:
            m=3*k+max(d[1:])-2*min(d)
            G=tuple(m+x for x in d)
            for a in triples(k):
                numbers(G,a)
                count+=1
    for k in (1,2,5,12):
        for h in range(12):
            for H in triples(h):
                d=tuple(2*i-2-x for i,x in enumerate(H))
                m=3*k+max(d[1:])-2*min(d)
                assert m<=3*k+2*h+6
                G=tuple(m+x for x in d)
                for a in triples(k):
                    numbers(G,a)
                    count+=1
                if H[:2]==(0,0):
                    assert m==3*k+2*max(2,h-2)+max(0,2-h)
    print('Grouping, total degrees and boundary cases',count)

@cache
def raw(k,p):
    return power(k,p)

def test_span(k,p,d,n):
    # Read coefficients of R^p L, and multiply them by R-coefficient
    # monomials of degree n-p. Keep the multidegrees in R and L separate.
    coeff=raw(k,p)
    def rows():
        for mon in multisets(range(k+1),n-p):
            for idx in range(p*k+d+1):
                v={}
                for j in range(max(0,idx-p*k),min(d,idx)+1):
                    for m,c in coeff[idx-j].items():
                        v[(tuple(sorted(m+mon)),j)]=c
                yield v
    target=comb(n+k,k)*(d+1)
    r=rank(rows())
    assert r==target,(k,p,d,n,target,r)
    return r

def spans():
    ntests=total=0
    for k in [1,2,3,4]:
        for p in [1,2,3,5,7,9,11]:
            if k==4 and p>3:continue
            if k==3 and p>5:continue
            for d in range(k+1):
                n=(p-1)*(k//2+1)+d+1
                total+=test_span(k,p,d,n)
                ntests+=1
    print('One marked factor, cases',ntests,'full dimensions',total,'mod',P)
    for k in range(1,500):
        for p in range(1,12):
            assert 7*k+p>(p-1)*(k//2+1)+k

if __name__=='__main__':
    check_counts()
    spans()
    print('All checks passed.')
