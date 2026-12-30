"""Normalized symmetric quotient P=Delta^(1-p) f. Exact coefficient recursion."""
from pathlib import Path
import sys
from flint import fmpz_mat,nmod_mat,fmpq_mat
from functools import cache
from math import comb,prod
from itertools import combinations
from collections import defaultdict
prime=65521
def sgn(u):
    return (-1)**sum(a>b for i,a in enumerate(u) for b in u[i+1:])
def base(k):return k*(k-1)//2+sum([-2,-1,-1][:k])+sum(j//3 for j in range(max(0,k-3)))
@cache
def labels(k,e):
    def rec(k,s,h= -2,t=2):
        if k==0:
            if s==0:yield ()
            return
        for g in range(h,s//k+1):
            for i in range(max(t if g==h else 0,-g),3):
                for L in rec(k-1,s-g,g,i+1):yield ((g,i),)+L
    return tuple(rec(k,base(k)+e-k*(k-1)//2))
@cache
def choose(n,k):
    return comb(n,k) if n>=0 else (-1)**k*comb(k-1-n,k)
def add(out,key,c):
    if c:
        out[key]=out.get(key,0)+c
        if not out[key]:del out[key]
def extend(out,V,c):
    for t,v in V.items():add(out,t,c*v)
@cache
def rise(T,j):
    # Multiply by e_j on the side where the powers z^a stand.
    V={}
    for I in combinations(range(len(T)),j):
        u=tuple((h+(i in I),r) for i,(h,r) in enumerate(T))
        if len(set(u))==len(u):add(V,tuple(sorted(u)),sgn(u))
    return V
@cache
def factor(T,q,j):
    # product_i (1-z_i/Y)^q
    if not j:return {T:1}
    V={}
    for b in range(1,j+1):
        c=choose(q,b)
        if c:extend(V,nonempty(T,b,j),c)
    return V
@cache
def nonempty(T,b,j):
    if b==0:return {T:1} if j==0 else {}
    V={}
    for i in range(1,min(j-b+1,len(T))+1):
        for U,c in rise(T,i).items():
            extend(V,nonempty(U,b-1,j-i),(-1)**i*c)
    return V
@cache
def retained(T,q,j):
    # derivatives on retained particles against Y
    if not j:return {T:1}
    if not T:return {}
    V={}
    h,t=T[0]
    for u in range(j+1):
        for s in (range(1,min(t,u,q)+1) if u else [0]):
            c=(-1)**s*choose(q,s)*(comb(u-1,s-1) if u else 1)
            for a,b in retained(T[1:],q,j-u).items():
                A=((h+u,t-s),)+a
                if A[0] not in a:add(V,tuple(sorted(A)),sgn(A)*b*c)
    return V
def deriv(T):
    V={}
    for i,(h,t) in enumerate(T):
        U=T[:i]+((h-1,t),)+T[i+1:]
        if h+t and len(set(U))==len(U):add(V,tuple(sorted(U)),(h+t)*sgn(U))
    return V
def pivots(A):
    if not A.nrows() or not A.ncols():return []
    m,r=nmod_mat(A,prime).rref()
    piv=[]
    j=0
    for i in range(r):
        while not m[i,j]:j+=1
        piv.append(j)
        j+=1
    return piv
def sub(A,I=None,J=None):
    if I is None:I=range(A.nrows())
    if J is None:J=range(A.ncols())
    if not len(I) or not len(J):return fmpz_mat(len(I),len(J))
    return fmpz_mat([[A[i,j] for j in J] for i in I])
def certify(A,I):
    B=sub(A,I)
    J=pivots(B)
    K=[i for i in range(A.ncols()) if i not in J]
    if not J:
        assert not any(any(s) for s in A.tolist())
        return
    X,q=sub(B,None,J).solve(sub(B,None,K)).numer_denom()
    assert sub(A,None,J)*X==q*sub(A,None,K)
def rows(V,n,exact=True):
    if not V:return fmpz_mat(0,n)
    A=fmpz_mat(V)
    I=pivots(A.transpose())
    if exact and len(I)<min(A.nrows(),n):certify(A,I)
    return sub(A,I)
def rank(A):return len(pivots(A))
def stack(A,B):
    if not A.nrows():return B
    if not B.nrows():return A
    return fmpz_mat(A.tolist()+B.tolist())
def report(p=2,upto=6):
    assert __debug__ and p==2
    from mix import joint,cuts
    for k in range(2,upto+1):
        for e in range(5 if k==5 else 3 if k<=6 else 2):
            A=joint(k,e,0)
            dims=[]
            for B in (*cuts(A),A):
                I=pivots(B.transpose())
                if len(I)<min(B.nrows(),B.ncols()):certify(B,I)
                dims.append(len(I))
            print('joint',p,k,e,base(k)+e,len(labels(k,e)),tuple(dims),flush=True)
if __name__=='__main__':report(*map(int,sys.argv[1:]))
