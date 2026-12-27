# Historical countercheck only. Use pair_audit.py to compare both shift conventions.
from collections import defaultdict
from itertools import combinations,permutations
from math import comb,prod
from functools import lru_cache
import sympy as sp
sgn=lambda a:(-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])
def fall(n,k):return prod(n-i for i in range(k))
@lru_cache(None)
def transfer(seq,d):
    K=defaultdict(int)
    for i,(a,b) in enumerate(seq):
        for r in range(b+1):
            u=comb(b,r)*fall(d,b-r)
            if not u:continue
            rows=seq[:i]+((a+d,r),)+seq[i+1:]
            if len(set(rows))<len(seq):continue
            K[tuple(sorted(rows))]+=u*sgn(rows)
    return dict(K)
def moves(seq,ds):
    B={seq:1}
    for d in ds:
        C=defaultdict(int)
        for q,x in B.items():
            for j,a in transfer(q,d).items():C[j]+=x*a
        B=C
    return B
P3=list(permutations(range(3)))
@lru_cache(None)
def small(seq):
    # det action on Delta3^2 at y=1 after division by Delta3
    out=0
    for a in P3:
        for b in P3:
            p=[x+y for x,y in zip(a,b)]
            c=[x+d for x,(d,r) in zip(p,seq)]
            out+=sgn(a)*sgn(b)*prod(fall(x,r) for x,(d,r) in zip(p,seq))*(c[1]-c[0])*(c[2]-c[0])*(c[2]-c[1])//2
    return out

def dmin(k):
    return sum([-2,-1,-1]+[j//3-1 for j in range(3,k)])
def occupied(k):
    return tuple((d,r) for d in range(-2,k//3-1) for r in range(3) if d+r>=0)
def partitions(q,a=1):
    if q==0:yield ()
    for j in range(a,q+1):
        for tail in partitions(q-j,j):yield (j,)+tail
def expansion(v,t):
    from math import factorial
    for part in partitions(t):
        yield part,sp.Rational(v**len(part),prod((part.count(x) and x**part.count(x)*factorial(part.count(x))) for x in set(part)))
@lru_cache(None)
def mulout(seq,ds):
    C={seq:1}
    for d in ds:
        new=defaultdict(int)
        for a,v in C.items():
            for i,(l,r) in enumerate(a):
                b=a[:i]+((l+d,r),)+a[i+1:]
                if len(set(b))==len(b):new[tuple(sorted(b))]+=v*sgn(b)
        C=new
    return C
@lru_cache(None)
def shifted(seq,s):
    from itertools import product
    v=defaultdict(int)
    for rr in product(*(range(r+1)for d,r in seq)):
        b=tuple((d+s,t)for (d,r),t in zip(seq,rr))
        if len(set(b))==len(seq):
            v[tuple(sorted(b))]+=sgn(b)*prod(comb(r,t)*fall(s,r-t)for (d,r),t in zip(seq,rr))
    return v
@lru_cache(None)
def contract(seq,j):
    k=len(seq);m=k-3
    # coefficient of w^(-j) after the last three variables stand at w,
    # dividing by the triple Vandermonde and all (w-z)^7.
    res=defaultdict(int)
    for inds in combinations(range(k),3):
        left=tuple(a for i,a in enumerate(seq) if i not in inds)
        right=tuple((d,r) for i,(d,r) in enumerate(seq) if i in inds)
        sign=(-1)**((sum(inds)-(3*m+3))%2)
        rem=j+sum(d for d,r in seq)-dmin(k)-sum(d for d,r in left)+dmin(m)
        for u in range(rem+1):
            for l,w in expansion(-2,u):
                V=sum(v*y*small(op) for Q,v in shifted(right,2*m).items() for op,y in moves(Q,tuple(-x for x in l)).items())
                if not V:continue
                for b,c in expansion(7,rem-u):
                    for op,y in moves(left,l).items():
                        if y:
                            for J,a in mulout(op,b).items():
                                if a:res[J]+=a*y*c*sign*w*V
    return {u:r for u,r in res.items() if r}
def collapse(c,t):
    out=defaultdict(int)
    for seq,v in c.items():
        for g,w in contract(seq,t).items():out[g]+=v*w
    return {seq:v for seq,v in out.items() if v}
def three(seq,x):
    A=0
    for a in P3:
        for b in P3:
            p=[u+v for u,v in zip(a,b)]
            c=[y+d for y,(d,r) in zip(p,seq)]
            w=sgn(a)*sgn(b)*prod(fall(y,r) for y,(d,r) in zip(p,seq))
            if w:A+=w*sp.Matrix([[s**i for s in x]for i in c]).det()
    return sp.cancel(A/prod(x[j]-x[i] for i,j in combinations(range(3),2)))
def eval3(A,x):
    return sum(v*three(seq,x) for seq,v in A.items())
def test():
    z=sp.symbols('x y z')
    h=sp.Symbol('h')
    def K(p):return sum(x*x*sp.diff(p,x) for x in z)
    def v(ds):
        C={occupied(12):1}
        for t in (0,)*(3-len(ds))+ds:
            C=collapse(C,t)
        return eval3(C,z)
    for ds in [(1,),(2,),(1,1),(3,),(2,1),(1,1,1)]:print(ds,v(ds))
    T=-3*h*K(K(v((1,))))+3*K(2*h*v((2,))+h*(h-1)*v((1,1)))-(6*h*v((3,))+6*h*(h-1)*v((2,1))+h*(h-1)*(h-2)*v((1,1,1)))
    print(sp.factor(T))
    x,y,w=z
    expected=-41472*h*(754110*h**2+785088*h+175009)*(x*x+y*y+w*w-x*y-x*w-y*w)
    assert sp.expand(T-expected)==0
if __name__=='__main__':test()

