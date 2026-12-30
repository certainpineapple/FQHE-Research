"""Integer JK determinants and exact column membership. Only dependency is python-flint."""
import os,sys
from functools import cache,lru_cache
from flint import fmpz_mpoly_ctx,fmpq_mat,fmpz_mat,nmod_mat
from itertools import combinations,permutations,product
from math import prod,comb
from time import perf_counter
start=perf_counter()
def log(*v):print(round(perf_counter()-start,2),*v,flush=True)
@cache
def ring(n):
    return fmpz_mpoly_ctx.get(tuple('e'+str(i+1) for i in range(n)))
@cache
def vars0(n):
    return (ring(n).constant(1),)+ring(n).gens()
def sign(v):return (-1)**sum(i>j for i,j in combinations(v,2))
def choices(k,s,r):
    # k distinct columns (a,t) with a+t>=0, 0<=t<=r, sum a=s.
    # Sum of all negative a is -1 for r=1 or -4 for r=2.
    ub=s+(1 if r==1 else 4)
    tags=[(a,t) for a in range(-r,ub+1) for t in range(r+1) if a+t>=0]
    def rec(m,k,s):
        if not k:
            if s==0:yield ()
            return
        for j in range(m,len(tags)-k+1):
            if sum(t[0] for t in tags[j:j+k])>s:break
            for v in rec(j+1,k-1,s-tags[j][0]):yield (tags[j],)+v
    yield from rec(0,k,s)
def patterns(h,t):
    for mask in product((0,1),repeat=2*h):
        k=9-h-sum(mask)
        d=t-36-9*comb(h,2)+sum((1+i%2)*j for i,j in enumerate(mask))
        for n in range(d+2):
            for T in choices(k,d-n,1):
                for e in ([(n,)] if h==1 else [(a,n-a) for a in range(n+1)]):
                    if h==1 or (mask[:2],e[0])<=(mask[2:],e[1]):yield mask,T,e
def inputs(n,e):
    assert n==9
    return list(choices(n,e-1,2))
@cache
def jk(n,a,t,central):
    # z^(a+t) f^(t+1)/(t+1)! in C[z]/f, increasing powers
    E=vars0(n)
    F=[(-1)**(n-j)*E[n-j] if not central or j!=n-1 else 0*E[0] for j in range(n+1)]
    col=[comb(j,t+1)*F[j] for j in range(t+1,n+1)]+[0*E[0]]*t
    for _ in range(a+t):
        p=col[-1]
        col=[u-p*b for u,b in zip([0*E[0]]+col[:-1],F)]
    return col
@lru_cache(maxsize=950)
def wedge(n,T,central=True):
    if not T:return {0:vars0(n)[0]}
    V=wedge(n,T[:-1],central);out={}
    for i,c in enumerate(jk(n,*T[-1],central)):
        if not c:continue
        for m,p in V.items():
            if m>>i&1:continue
            a=m|1<<i
            v=c*p
            if (m>>i).bit_count()%2:v=-v
            if a in out:out[a].iadd(v)
            else:out[a]=v
    return out
def exps(k,t,_):
    # e_1=0
    def rec(j,b):
        if j==0:
            if b==0:yield ()
            return
        for i in range(1 if j==1 else b//j+1):
            for z in rec(j-1,b-i*j):
                yield z+(i,)
    yield from rec(k,t)
P=65521
def coords(F,idx):
    a=[[0]*len(idx) for v in F]
    for row,v in zip(a,F):
        for e,c in v.terms():row[idx[e]]=int(c%P)
    return nmod_mat(a,P)
def piv(M):
    A,r=M.rref()
    return [next(i for i in range(A.ncols()) if A[j,i]) for j in range(r)]
def verify(k,t,Q,R,idx):
    J=list(idx)
    cols=[J[i] for i in piv(coords(Q,idx))]
    assert len(cols)==len(Q)
    C=fmpz_mat([[g[a] for a in cols] for g in Q]).transpose()
    Y=fmpz_mat([[g[a] for a in cols] for g in R]).transpose()
    U,den=C.solve(Y).numer_denom()
    for j,f in enumerate(R):
        g=ring(k).constant(0)
        for i,h in enumerate(Q):
            if U[i,j]:g.iadd(h*U[i,j])
        assert f*den==g,(k,t,j)
    log('exact inclusion',t,'JK basis',len(Q),'checked',len(R),'common denominator digits',len(str(den)))
