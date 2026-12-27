"""Tests for colored_power and mixed_cut. All exact integers or residues."""
from itertools import product,permutations
from collections import defaultdict
from functools import cache
from math import comb,prod,factorial
from fractions import Fraction as Q
from random import Random
from mark_check import rank
from readout import P
from direct_check import triples
if not __debug__:
    raise SystemExit('Keep assertions enabled.')

@cache
def rowterms(v,n):
    return [(a,prod(comb(b,i) for b,i in zip(v,a)))
            for a in product(*(range(x+1) for x in v)) if sum(a)==n]

def product_kernel(rows,powers):
    k=len(rows)
    a={(0,)*k:1}
    for indices,n in zip(powers,rows):
        b=defaultdict(int)
        for x,c in a.items():
            for y,d in rowterms(indices,n):
                b[tuple(u+v for u,v in zip(x,y))]+=c*d
        a=b
    return {z:(-1)**sum(rows)*v for z,v in a.items()}

def block(p,colors):
    k=len(colors)
    mat=[tuple(p-int(a==b) for b in colors) for a in colors]
    bounds=[sum(t)+1 for t in mat]
    expected=prod(comb(p*k,colors.count(a)) for a in set(colors))
    cols=defaultdict(list)
    for r in product(*(range(b) for b in bounds)):
        if any(i>0 and colors[i]==colors[i-1] and r[i]<r[i-1] for i in range(k)):continue
        cols[sum(r)].append(r)
    total=0
    for weight,rows in cols.items():
        def generator():
            for r in rows:
                result=product_kernel(r,mat)
                yield {c:result.get(c,0) for c in rows}
        n=rank(generator())
        assert n==len(rows),(p,colors,weight,n,len(rows))
        total+=n
    assert total==expected
    return total

def ranks():
    count=total=0
    for k,p in [(1,1),(2,1),(2,2),(2,7),(2,12),(3,1),(3,2),(3,3),(4,1)]:
        for colors in sorted(set([tuple(range(k)),(0,)*k,(0,)*(k-1)+(1,)])):
            total+=block(p,colors)
            count+=1
    for a in [(0,0,1,1),(0,0,1,2)]:
        total+=block(1,a)
        count+=1
    print('Direct product matrices, ordered or grouped',count,'dimension sum',total,'mod',P)

def parity(r):
    return (-1)**sum(a>b for i,a in enumerate(r) for b in r[i+1:])

def identity():
    gen=Random(931)
    n=0
    for a in [(1,1,1),(2,2,1),(1,3,2),(3,0,3),(5,0,0),(0,1,4)]:
        k=sum(a)
        for p in [1,2,12]:
            for _ in range(3):
                x=gen.sample(range(1,100),k)
                y=gen.sample(range(101,200),k)
                intervals=[list(range(sum(a[:i]),sum(a[:i+1]))) for i in range(3)]
                G=prod((1-u*v)**p for u in x for v in y)
                V=prod((x[j]-x[i])*(y[j]-y[i]) for g in intervals for i in g for j in g if i<j)
                d=prod(1-x[i]*y[j] for g in intervals for i in g for j in g)
                alt=0
                for groups in product(*(permutations(g) for g in intervals)):
                    r=sum(groups,())
                    alt+=parity(r)*(G//prod(1-x[i]*y[j] for i,j in enumerate(r)))
                assert alt==V*(G//d)
                n+=1
    print('Alternating kernel with distinct or empty colors',n)

def g(k,p,i):
    # The integral of prod_j (z-x_j)^(p-delta_ij), using rational arithmetic.
    v=[p-int(i==j) for j in range(k)]
    ans=defaultdict(int)
    for e in product(*(range(d+1) for d in v)):
        deg=p*k-sum(e)
        c=Q((-1)**sum(e)*prod(comb(u,a) for u,a in zip(v,e)),deg)
        for j in range(k):
            m=list(e)
            m[j]+=deg
            ans[tuple(m)]+=c
    return dict(ans)

def dunkl(f,p,i):
    ans=defaultdict(int)
    for e,c in f.items():
        a=e[i]
        if a:
            m=list(e);m[i]-=1
            ans[tuple(m)]+=c*a
        for j,b in enumerate(e):
            if i==j:continue
            for r in range(min(a,b),max(a,b)):
                m=list(e)
                m[i],m[j]=r,a+b-1-r
                ans[tuple(m)]+=p*c*(1 if b>a else -1)
    return {m:v for m,v in ans.items() if v}

def operators():
    n=0
    for k,p in [(1,1),(1,12),(2,1),(2,2),(2,12),(3,1),(3,3),(4,1),(4,2)]:
        q=k*p
        for i in range(k):
            f=g(k,p,i)
            assert all(not dunkl(f,p,j) for j in range(k) if i!=j)
            F=f
            for _ in range(q):
                F=dunkl(F,p,i)
            assert F=={(0,)*k:k*(-1)**(q-1)*factorial(q-1)}
            for e in product(*(range(d+1) for d in [min(q,3)]*k)):
                if sum(e)!=q:continue
                h={e:1}
                v=Q(0)
                @cache
                def act(r):
                    if not any(r):return h
                    j=next(i for i,u in enumerate(r) if u)
                    a=list(r);a[j]-=1
                    return dunkl(act(tuple(a)),p,j)
                for r,b in f.items():v+=b*act(r).get((0,)*k,0)
                assert v==int(e[i]==q)*k*(-1)**(q-1)*factorial(q-1)
                n+=1
                act.cache_clear()
    print('Exact differential and exchange pairings',n)

def groups():
    n=0
    for k in range(1,32):
        for a in triples(k):
            basic=[(1,2,2),(2,1,2),(2,2,1)]
            for i in range(3):
                assert sum(a[j]*basic[j][i] for j in range(3))==2*k-a[i]
                for d in range(1,13):
                    left=12*k-a[i]+d-d*(k-a[i])
                    assert left>(d-1)*(a[i]+1)
            for delta in [(-2,0,1),(-2,-1,2),(-3,0,2),(-3,1,1),(-6,-1,0),(0,-4,-2)]:
                m=2*k+max(delta[1:])-2*min(delta)
                G=[m+x for x in delta]
                M=min(G)
                v=M-2*k
                extras=[g-M for g in G]
                assert v>=max(extras[1:])
                assert all(2*k-a[i]+v+extras[i]==G[i]-a[i] for i in range(3))
                n+=1
    print('Critical packing and independent multipliers',n)

def maximum_spin():
    count=0
    for h in range(1,301):
        c=2*max(2,h-2)+max(0,2-h)
        for k in (1,2,3,10,200,201,1000,1000000):
            m=2*k+c
            assert 2*min(m-2,m,m+2-h)==2*k+max(m,m+2-h)
            if h<=23:assert 7*m-2*h+2-3*k>(h-1)*(k//2+1)
            m=max(m,2*h+6)
            K=min((m-c)//2,(14*m-6*h+4)//(h+5))
            assert m>=2*K+c and 7*m-2*h+2-3*K>(h-1)*(K//2+1)
            assert m+2-h>=K
            count+=1
    print('Highest spin size and body number bounds',count)

if __name__=='__main__':
    groups()
    maximum_spin()
    identity()
    operators()
    ranks()
    print('All checks passed.')
