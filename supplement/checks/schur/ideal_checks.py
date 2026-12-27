"""Exact determinants witnessing all required relative ranks and closed-shell coefficients.
Standard Python >= 3.10. No floating point or external dependencies.
"""
from functools import lru_cache
from itertools import combinations, permutations, product
from math import prod
from random import Random
if not __debug__: raise RuntimeError("Use Python with assertions enabled.")


def parity(seq):
    return (-1)**sum(x>y for j,x in enumerate(seq) for y in seq[j+1:])


def bare_coefficient(rows, powers, F=None, *, ordered_B=False):
    """Coefficient in det(shifted derivative rows) times Delta^2."""
    n=len(rows)
    @lru_cache(None)
    def step(A,B,C):
        if not C:
            return 1
        x=powers[n-C.bit_count()]
        total=0
        for i,(d,r) in enumerate(rows):
            if not (C>>i & 1):
                continue
            b=x-d
            if b<0 or b>2*(n-1):
                continue
            if ordered_B:
                assert F is None
                weight=prod(x+1+t for t in range(r))
            elif F is None:
                weight=prod(b-t for t in range(r))
            else:
                weight=prod(x+1+t for t in range(r))*prod(F-x+1+t for t in range(2-r))
            if not weight:
                continue
            for a in range(max(0,b+1-n),min(n,b+1)):
                c=b-a
                if not ((A>>a)&(B>>c)&1):
                    continue
                cnt=sum((m&((1<<j)-1)).bit_count() for m,j in [(A,a),(B,c),(C,i)])
                aa,bb=A^(1<<a),B^(1<<c)
                total+=(-1)**cnt*weight*step(min(aa,bb),max(aa,bb),C^(1<<i))
        return total
    return step(*([(1<<n)-1]*3))


def derivative_table(point):
    """All derivatives of Delta^2, through order two in each argument."""
    n=len(point)
    tab={(0,)*n:1}
    for i,j in combinations(range(n),2):
        b=point[j]-point[i]
        factors=[(0,0,b*b),(1,0,-2*b),(0,1,2*b),(2,0,1),(1,1,-2),(0,2,1)]
        tmp={}
        for k,v in tab.items():
            for r,s,c in factors:
                if k[i]+r>2 or k[j]+s>2: continue
                a=list(k)
                a[i]+=r
                a[j]+=s
                a=tuple(a)
                tmp[a]=tmp.get(a,0)+v*c
        tab=tmp
    return {k:v*2**k.count(2) for k,v in tab.items()}


def candidates(n,degree):
    shifts=degree-n*(n-1)
    rows=[(d,r) for d in range(-2,shifts+2*n-1) for r in range(3) if d+r>=0]
    for c in combinations(rows,n):
        if sum(d for d,r in c)==shifts:
            yield c


def pivots(n,weight,rank):
    # Points of sum zero implement the orthogonal CM-ground projection.
    rng=Random(100*n+weight)
    points=[]
    while len(points)<rank:
        u=tuple(rng.sample(range(-9,10),n-1))
        w=u+(-sum(u),)
        if len(set(w))==n and all(set(w)!=set(v) and set(w)!={-x for x in v} for v in points):
            points.append(w)
    tables=[derivative_table(u) for u in points]
    perms=[(v,parity(v)) for v in permutations(range(n))]
    piv={}
    cols=[]
    for col in candidates(n,n*(n-1)//2+weight):
        vals=[0]*rank
        for v,sgn in perms:
            rs=tuple(col[i][1] for i in v)
            aa=[sum(col[i]) for i in v]
            for j,(p,tab) in enumerate(zip(points,tables)):
                vals[j]+=sgn*tab[rs]*prod(t**a for t,a in zip(p,aa))
        # Exact integral row elimination.
        from math import gcd
        for j in range(rank):
            if not vals[j]: continue
            if j not in piv:
                piv[j]=vals
                cols.append(col)
                break
            w=piv[j]
            k=vals[j]
            vals=[w[j]*x-k*y for x,y in zip(vals,w)]
            g=gcd(*vals)
            if g: vals=[x//g for x in vals]
        if len(piv)==rank: break
    print(f'N={n}  weight={weight}  relative rank >= {len(piv)}  expected {rank}',flush=True)
    assert len(piv)==rank
    return points,cols


def symdim(n,d):
    p=[1]+[0]*d
    for a in range(2,n+1):
        for j in range(a,d+1): p[j]+=p[j-a]
    return p[d]


def run():
    three=bare_coefficient(((0,0),(-1,1),(-2,2)),(0,1,2))
    six=bare_coefficient(((-2,2),(-1,1),(-1,2),(0,0),(0,1),(0,2)),(0,1,2,5,8,10))
    nine=bare_coefficient(tuple(sorted((a-r,r) for r in range(3) for a in range(3))),
                          (0,1,2,5,8,11,14,15,16),16)
    print('three, six, nine',three,six,nine,flush=True)
    assert (three,six,nine)==(132,407952,16723648428182784)
    for ns,output,value in (
            ((1,1,1),(0,1,2),132),
            ((1,2,1),(0,1,2,6),-684),
            ((1,1,2),(0,1,2,5),3240),
            ((1,2,2),(0,1,2,5,8),22392)):
        rows=tuple((a-r,r) for r,n in enumerate(ns) for a in range(n))
        result=bare_coefficient(rows,output,ordered_B=True)
        assert result==value
        print('general hole test, colors, monomial, coefficient',ns,output,result)
    for d in (2,3,4):
        pivots(4,d,symdim(4,d))
    for d in range(6,11):
        pivots(5,d,symdim(5,d)-1)


if __name__=='__main__':
    run()

