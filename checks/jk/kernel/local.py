"""Exact elementary polynomial calculations, no floating point."""
from functools import lru_cache as cache0
from itertools import combinations,permutations,product
from math import prod,comb,factorial
from collections import defaultdict
cache=cache0(None)

def shifts(k,r=3):
    return sorted((a-t,t) for a in range(k+r) for t in range(r))[:k]
def formcols(k,j,r=3):
    """k distinct (shift=a-t,t), sum j."""
    def rec(l,u,start,ans):
        if not l:
            if u==0: yield tuple(ans)
            return
        a,b=start
        end=u//l
        for h in range(a,end+1):
            for t in range(max(b if h==a else 0,-h),r):
                yield from rec(l-1,u-h,(h,t+1),ans+[(h,t)])
    yield from rec(k,j,(1-r,0),[])
def sign(p):
    return (-1)**sum(a>b for i,a in enumerate(p) for b in p[i+1:])
@cache
def fall(x,j):
    return prod(range(x-j+1,x+1)) if x>=j else 0

# delta = det z_i^j
@cache
def delta2(b):
    k=len(b)
    if b[0]<0 or b[-1]>2*k-2 or any(sum(b[:i])<i*(i-1) for i in range(2,k)):return 0
    s=0
    for a in permutations(range(k)):
        c=[x-y for x,y in zip(b,a)]
        if min(c)>=0 and max(c)<k and len(set(c))==k:
            s+=sign(a)*sign(c)
    return s
def direct(alpha,T,p=2):
    k=len(alpha)
    s=0
    for u in permutations(T):
        b=tuple(a-h for a,(h,t) in zip(alpha,u))
        f=prod(fall(x,t) for x,(h,t) in zip(b,u))
        if not f:continue
        if p==2: s+=sign(u)*f*delta2(tuple(sorted(b)))
        elif sorted(b)==list(range(k)):s+=sign(u)*sign(b)*f
    return s

# F(z) = z^k + c1 z^(k-1)..., indexed monomials as sorted tuples of subscripts.
def inc(y,key,a):
    if a:
        y[key]=y.get(key,0)+a
        if not y[key]:del y[key]
def mul(x,y):
    z={}
    for a,i in x.items():
        for b,j in y.items():inc(z,tuple(sorted(a+b)),i*j)
    return z
@cache
def red(k,n,central=False):
    if n<k:
        return tuple({():1} if i==n else {} for i in range(k))
    y=[{} for i in range(k)]
    for j in range(1+int(central),k+1):
        for i,p in enumerate(red(k,n-j,central)):
            for a,c in p.items(): inc(y[i],tuple(sorted((j,)+a)),-c)
    return tuple(y)
@cache
def jkcol(k,h,t,central=False):
    # F^(t+1)/(t+1)!
    y=[{} for i in range(k)]
    for j in range(k-t):
        if j==1 and central:continue
        for i,p in enumerate(red(k,k-j+h-1,central)):
            for a,c in p.items(): inc(y[i],tuple(sorted(((j,) if j else ())+a)),c*comb(k-j,t+1))
    return tuple(y)
def jk(k,T,central=False):
    v={0:{():1}}
    for h,t in T:
        u=defaultdict(dict)
        for i,p in enumerate(jkcol(k,h,t,central)):
            if not p:continue
            for b,x in v.items():
                if b>>i&1:continue
                m=b|1<<i
                s=(-1)**((b>>i).bit_count())
                for a,c in mul(p,x).items():inc(u[m],a,s*c)
        v={b:x for b,x in u.items() if x}
    return v.get((1<<k)-1,{})
@cache
def pieri(alpha,e):
    if not e:return int(alpha==tuple(range(len(alpha))))
    s=0
    for I in combinations(range(len(alpha)),e[-1]):
        b=tuple(a-(i in I) for i,a in enumerate(alpha))
        if b[0]>=0 and len(set(b))==len(b):s+=pieri(b,e[:-1])
    return s*(-1)**e[-1]
def coeff(alpha,f):
    return sum(j*pieri(alpha,b) for b,j in f.items())
