"""Second certificate for excluding a mixed contact.
No import of the other certificate. Uses the raw, unnormalized restriction,
the finite product over all pairs, and three small alternating sums.
"""
from itertools import permutations, combinations, product
from collections import defaultdict
from functools import cache
from math import prod,comb
p = 1000003

def words(k,extra):
    # all k-element subsets of (input exponent minus derivative, derivative)
    # starting from the k least weights
    lab=sorted((u-i,i) for u in range(k+extra+1) for i in range(3))
    t=sum(a for a,b in lab[:k])+extra
    def visit(i,k,t):
        if not k:
            if t==0: yield ()
            return
        for j in range(i,len(lab)-k+1):
            if sum(a for a,b in lab[j:j+k])>t:break
            for w in visit(j+1,k-1,t-lab[j][0]):yield (lab[j],)+w
    yield from visit(0,k,t)
def sign(w):
    return -1 if sum(a>b for a,b in combinations(w,2))%2 else 1
perm=[(s,sign(s))for s in permutations(range(3))]

# Delta_3^2 as a polynomial
d=defaultdict(int)
for a,s in perm:
    for b,t in perm:d[tuple(i+j for i,j in zip(a,b))]+=s*t
delta={u:k for u,k in d.items() if k}
@cache
def weight(e,r): # coefficient of z^e after r differentiations
    return prod(range(e+1,e+r+1))
@cache
def jet(w):
    # coefficient of Delta_3 after setting all three variables to 1
    # sum row permutations in the determinant of Taylor coefficients
    ans=0
    for a,s in delta.items():
        e=tuple(i+u for i,(u,r) in zip(a,w))
        mat=[[comb(x,j) if x>=j else 0 for j in range(3)] for x in e]
        ans+=s*prod(weight(x,r) for x,(_,r) in zip(e,w))*sum(
            v*prod(mat[i][a[i]] for i in range(3)) for a,v in perm)
    return ans%p

@cache
def poly(i):
    # elementary coefficients in the triple of inverse variables, doubled
    return [(a,prod((-1)**j*comb(2,j) for j in a))for a in product(range(3),repeat=3) if sum(a)==i]
@cache
def shift(R,ls):
    # multiply each selected left row by a power, accumulate all
    # exponent changes in the triple
    if not ls:return jet(R)
    a=0
    for r,t in poly(ls[-1]):
        u=tuple((x-y,k)for (x,k),y in zip(R,r))
        if len(set(u))==3:a+=t*sign(u)*shift(tuple(sorted(u)),ls[:-1])
    return a%p
@cache
def left(W,l):
    # antisymmetric straightening, exact horizontal shifts from 0 to 6
    if l<0 or l>6*len(W):return {}
    if not l:return {(W,()):1}
    d=defaultdict(int)
    for i in range(min(l,6)+1):
        u=W[-1][0]+i,W[-1][1]
        for (V,T),n in left(W[:-1],l-i).items():
            if u in V: continue
            y=tuple(sorted(V+(u,)));a=tuple(sorted(T+(i,))) if i else T
            d[y,a]+=n*(-1)**sum(b>u for b in V)
    return {a:t for a,t in d.items() if t}
@cache
def split(W):
    n=len(W)
    for_masks=[]
    for ix in combinations(range(n),3):
        R=tuple(W[i] for i in ix)
        if sum(a[1] for a in R)<3:continue
        A=tuple(W[i]for i in range(n) if i not in ix)
        for_masks.append((A,R,(-1)**((3*n-6)-sum(ix))))
    return for_masks
@cache
def outer(W,j):
    # raw coefficient of Y^(7L-j).  Three variables coalesce at Y.
    L=len(W)-3
    d=defaultdict(int)
    for A,R,s in split(W):
        l=3+sum(u for u,r in R)-L+j
        if l<0:continue
        S=tuple((u+2*L,r)for u,r in R)
        for (V,T),t in left(A,l).items():
            d[V]+=s*t*shift(S,T)
    return [(u,b%p)for u,b in d.items()if b%p]
@cache
def inner(W):
    # merge at 0. The factor prod(x-u)^2 is now expanded in u at 0.
    assert len(W)==6
    d=defaultdict(int)
    for A,R,s in split(W):
        l=-3-sum(a for a,r in R)
        if l<0:continue
        assert l<=1
        T=tuple((a+6,r)for a,r in A)
        if l==0:d[T]+=s*jet(R)
        else:
            c=-2*s*sum(jet(R[:i]+((a+1,r),)+R[i+1:])for i,(a,r)in enumerate(R))
            for i,(a,r) in enumerate(T):
                q=T[:i]+((a-1,r),)+T[i+1:]
                if len(set(q))==3:d[tuple(sorted(q))]+=sign(q)*c
    return [(u,b%p)for u,b in d.items() if b%p]
@cache
def remaining(T,x):
    # explicit three-row polynomial at distinct free points x
    a=0
    for l,d in delta.items():
        for b,v in perm:
            a+=d*v*prod(weight(T[r][0]+l[i],T[r][1])*pow(x[i],T[r][0]+l[i],p)%p for i,r in enumerate(b))
    return a*pow(prod(b-a for a,b in combinations(x,2))*prod(x)**7,-1,p)%p
@cache
def two(W,j,k):
    d=defaultdict(int)
    for A,a in outer(W,j):
        for B,b in outer(A,k):
            for C,c in inner(B):d[C]+=a*b*c
    return [(u,b%p)for u,b in d.items() if b%p]
def value(W,x,j,k):
    return sum(coef*remaining(a,x) for a,coef in two(W,j,k))%p
@cache
def targetx(x):
    f=[1]
    for y in x*7:f=[a-y*b for a,b in zip(f+[0],[0]+f)]
    return f
def target(x,j,k):
    # coefficient in prod(1-x/Y)^7 prod(1-x/Z)^7 (1-Z/Y)^21
    f=targetx(x)
    return sum((a-b)**2 for a,b in combinations(x,2))*sum(
        f[j-u]*f[k+u]*(-1)**u*comb(21,u) for u in range(22)
        if 0<=j-u<=21 and 0<=k+u<=21)%p

def proof():
    W=list(words(12,3))
    assert len(W)==82
    piv={};det=1
    for l in range(-3,4):
        for j in range(-2,l//2+1):
            k=l-j
            for i in range(1,12):
                x=(1,1+2*i,5+2*i*i)
                row=[value(w,x,j,k)for w in W]+[target(x,j,k)]
                for b,t in piv.items():
                    if row[b]:row=[(u-row[b]*v)%p for u,v in zip(row,t)]
                a=next((a for a,b in enumerate(row) if b),None)
                if a is None:continue
                det=det*row[a]%p
                piv[a]=[b*pow(row[a],-1,p)%p for b in row]
        print('degree',l,'columns',len(W)+1,'rank',len(piv),flush=True)
    assert len(piv)==83
    print('p',p,'product of pivot entries',det)
if __name__=='__main__':proof()
