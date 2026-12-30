"""Exact coefficient probes for all JK minors."""
from cert import *
import os
from flint import fmpz_mat,nmod_mat
def dmap(T):
    V={}
    for i,(h,t) in enumerate(T):
        if h+t:
            U=T[:i]+((h-1,t),)+T[i+1:]
            if len(set(U))==len(T):inc(V,tuple(sorted(U)),(h+t)*sign(U))
    return V

def retain(T,b,prefix=()):
    if not b:
        yield prefix+T,1
    elif T:
        h,t=T[0]
        yield from retain(T[1:],b,prefix+T[:1])
        if t:
            for u in range(1,b+1):
                for U,c in retain(T[1:],b-u,prefix+((h+u,t-1),)):
                    yield U,-c
@cache
def kept(T,d):
    V={}
    for U,c in retain(T,d):
        if len(set(U))==len(U):inc(V,tuple(sorted(U)),c*sign(U))
    return V

def high(T,b,shift=0):
    k=len(T)
    V={}
    for i,(h,t) in enumerate(T):
        a=k-1+h-b
        for j in range(min(k-1-t,a)+1):
            coef=(-1)**(i+j)*comb(k+3*shift-1-j,t)
            for U,m in kept(T[:i]+T[i+1:],a-j).items():
                accum(V,coef*m,emul(U,j))
    return V
def operator(k,e,b,shift=0):
    if b=='D':l,u=k,e-1
    else:l,u=k-1,deg(k)+e-b-deg(k-1)
    T=inputs(k,e)
    D=inputs(l,u)
    idx={v:i for i,v in enumerate(D)}
    H=fmpz_mat(len(D),len(T))
    for j,C in enumerate(T):
        for v,c in (dmap(C) if b=='D' else high(C,b,shift)).items():
            H[idx[v],j]=c
    return H
def select_rows(A):
    if not A:return []
    # Nonzero mod P proves independence. Verify exact rank separately.
    B,d=nmod_mat(fmpz_mat(A).transpose(),P).rref()
    piv=[]
    j=0
    for i in range(d):
        while not B[i,j]:j+=1
        piv.append(j)
        j+=1
    return [A[i] for i in piv]
@cache
def probes(k,e):
    if e<0:return []
    if deg(k)+e<0:return []
    if k==1:
        return [[int(t==0) for ((h,t),) in inputs(k,e)]] if deg(k)+e>=0 else []
    n=len(inputs(k,e))
    t=deg(k)+e
    V=[]
    for b in ['D']+list(range(t-max(0,deg(k-1)),(2*t+k-1)//k-1,-1)):
        W=probes(k,e-1) if b=='D' else probes(k-1,t-b-deg(k-1))
        if W:
            A=operator(k,e,b)
            V+=(fmpz_mat(W)*A).tolist()
    if not V:return []
    B=select_rows(V)
    # Full column rank is conclusive. Otherwise also check the integer rank.
    if len(B)!=n:
        assert fmpz_mat(V).rank()==len(B), (k,e,len(B))
    print("rank",k,e,n,len(B),len(V),flush=True)
    kept.cache_clear()
    return B
if __name__=='__main__':
    assert __debug__
    for k,e in [(6,2),(7,2),(8,3),(9,4),(10,3),(11,3),(12,4),(13,2),(14,3)]:
        probes(k,e)
