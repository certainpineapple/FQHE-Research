"""Exact small-system test: expand m Vandermondes directly on labelled orbitals."""
from itertools import combinations,combinations_with_replacement,product
from collections import defaultdict,Counter
from math import comb
from functools import cache
from sympy import SparseMatrix
def all_amps(m,N):
    F=m*(N-1)
    @cache
    def C(v,masks):
        if not v:return 1
        choices=[tuple(i for i in range(N) if x>>i&1 and i<=v[0]) for x in masks]
        s=0
        for a in product(*choices[:-1]):
            end=v[0]-sum(a)
            if end not in choices[-1]:continue
            a+=end,
            b=sum((mask%(1<<j)).bit_count()for mask,j in zip(masks,a))
            s+=(-1)**b*C(v[1:],tuple(sorted(x^(1<<j) for x,j in zip(masks,a))))
        return s
    def rec(n,t,j):
        if not n:
            if not t:yield ()
            return
        eps=m%2
        for a in range(max(j,t-(n-1)*F+eps*comb(n-1,2)),min(F,(t-eps*comb(n,2))//n)+1):
            if t-a>m*comb(N,2)-m*comb(N-n+1,2):continue
            for r in rec(n-1,t-a,a+eps):
                yield (a,)+r
    A={}
    for v in rec(N,m*comb(N,2),0):
        h=C(v,((1<<N)-1,)*m)
        if h:A[v]=h
    C.cache_clear()
    return A
@cache
def box(n,w):
    if n==0:return {0:1}
    if w<0:return {}
    R=Counter()
    for x in combinations(range(n+w),n):R[sum(x)-comb(n,2)]+=1
    return R
def check(m,N):
    A=all_amps(m,N)
    num=diff=0
    r=(m+1)//2
    F=m*(N-1)
    for cut in range(1,F+1):
        pts=defaultdict(dict)
        for v,t in A.items():
            a=sum(x<cut for x in v)
            v1,v2=v[:a],v[a:]
            d=sum(v1)-m*comb(a,2)
            if a and a<N:pts[a,d][v1,v2]=t
        for a in range(1,N):
            b=N-a
            u=cut-1-r*(a-1)
            v=F-cut-r*(b-1)
            X,Y=box(a,u),box(b,v)
            if not X or not Y:
                assert not any(i==a for i,j in pts)
                continue
            for d in set(X).union(Y).union(i for n,i in pts if n==a):
                Q=pts[a,d]
                x={t:i for i,t in enumerate(set(x for x,y in Q))}
                y={t:i for i,t in enumerate(set(y for x,y in Q))}
                rank=SparseMatrix(len(x),len(y),{(x[h],y[k]):c for (h,k),c in Q.items()}).rank()
                limit=min(X.get(d,0),Y.get(d,0))
                assert rank<=limit
                if m in [2,3]:assert rank==limit
                diff+=int(rank<limit)
                num+=int(limit>0)
    print('m N',m,N,'nonzero bound',num,'strict',diff,flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    for m,k in [(2,9),(3,8),(4,5),(5,4)]:
        for n in range(2,k+1):check(m,n)
