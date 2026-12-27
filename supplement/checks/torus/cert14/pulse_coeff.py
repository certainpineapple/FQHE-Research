"""Test L4 L4 L4 B acting on D(12,137 or 138) polynomials."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
from itertools import combinations,permutations,product
from math import comb,factorial,prod
from pathlib import Path
from functools import lru_cache
import numpy as np
import sys,time
p=65521
assert all(p%i for i in range(2,257))
if not __debug__:raise RuntimeError('assertions required')
here=Path(__file__).resolve().parent
start=time.perf_counter()
def msg(*a):print(round(time.perf_counter()-start,2),*a,flush=True)
def sg(q):return (-1)**sum(x>y for x,y in combinations(q,2))
I=[tuple(x for x in range(4) if x!=r) for r in range(4)]
def split(n):
    for c in combinations(range(n),3):
        rem=tuple(x for x in range(n)if x not in c)
        yield c,rem,(-1)**(sum(c)-3)
@lru_cache(None)
def matrix3():
    A=np.zeros((32,32,32,4),np.int64)
    for a in combinations(range(27),3):
        for i,b in enumerate(I):
            A[a+(i,)]=sum(sg(q)*prod(comb(x,y)for x,y in zip(a,q))for q in permutations(b))%p
    return A
def det3(Z):
    return matrix3()[tuple(Z.T)]
def contract(B,X,t):
    for r0 in range(4):
        ids=np.all(B[:,:3]==np.array(I[r0]),axis=1)
        g=B[ids,3:].astype(np.int64)
        x=X[ids].copy().astype(np.int64)
        T=np.concatenate([g[:,j]for i,j,s in split(9)])
        h=T@(32**np.arange(6))
        a,pos,map1=np.unique(h,return_index=True,return_inverse=True)
        v=np.zeros((len(a),x.shape[1]),np.int64)
        for (j,rest,s),k in zip(split(9),map1.reshape(84,-1)):
            scale=det3(g[:,j])[:,3]*s
            np.add.at(v,k,scale[:,None]*x)
        assert 84*len(x)*p**2<2**62
        v%=p
        keep=np.any(v,axis=1)
        U=T[pos[keep]]
        W=v[keep]
        d=t-9+r0-U.sum(1)
        msg('contract',r0,len(x),len(a),len(W),d.min(),d.max())
        yield r0,U,W,d
def collect(B,X,t):
    Z=np.zeros((4,75,75,4,4,X.shape[1]),np.int64)
    for r,U,W,d in contract(B,X,t):
        for j,k,s in split(6):
            L,R=det3(U[:,j]),det3(U[:,k])
            y=U[:,k].sum(1)
            assert 0<=y.min() and y.max()<75 and 0<=d.min() and d.max()<75
            M=(L[:,:,None]*R[:,None,:])%p
            y0=d*75+y
            out=Z[r].reshape(75*75,-1)
            # group by joint exponents using contiguous sorted segments
            order=np.argsort(y0)
            yy=y0[order]
            starts=np.flatnonzero(np.r_[1,np.diff(yy)])
            add=M.reshape(-1,16)[order,:,None]*W[order,None,:]
            assert len(U)*p**2<2**62
            out[yy[starts]]+=s*np.add.reduceat(add.reshape(len(U),-1),starts,axis=0)
            out%=p
    return Z
def vc(r,y):
    # [s^r] V3(0+s0,1+s1,y+s2) * (1+y+s0+s1+s2)^d / 3^d
    a=[0]*10
    for b in permutations(range(3)):
        for k in product(*(range(min(v,t)+1)for v,t in zip(b,r))):
            if k[0]!=b[0]:continue
            h=sum(r)-sum(k)
            u=sg(b)*prod(comb(j,z) for j,z in zip(b,k))*y**(b[2]-k[2])
            a[h]+=u*factorial(h)//prod(factorial(j-z)for j,z in zip(r,k))
    return a
def evals(Z,Y):
    h=Z.shape[1];K=Z.shape[-1]
    for y in Y:
        A=np.array([[pow(3,-x,p)*comb(x,i)*pow(1+y,x-i,p)%p if x>=i else 0 for x in range(h)]for i in range(10)],np.int64)
        R=np.array([vc(r,y) for r in product(range(4),repeat=3)],np.int64)%p@A%p
        S=np.array([[(-1)**sum(r)*pow(y,x-6+r[2],p)%p if x>=6-r[2]else 0 for x in range(h)]for r in product(range(4),repeat=3)],np.int64)
        V=R[:,:,None]*S[:,None,:]%p
        M=Z.transpose(0,3,4,1,2,5).reshape(-1,K)
        yield V.reshape(-1)@M%p

