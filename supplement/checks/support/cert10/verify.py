from pathlib import Path
from itertools import accumulate, permutations
from functools import lru_cache
from math import comb, factorial, prod
import sys,ctypes as ct, time
import numpy as np
if not __debug__:raise RuntimeError('Assertions are required.')
import os
P=int(os.getenv('TRIPRIME','65521'))
assert P in (65521,65519)
assert all(P%i for i in range(2,257))
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/('exact.dll' if sys.platform=='win32' else 'exact.so')))
I=np.ctypeslib.ndpointer(np.int32,flags='C_CONTIGUOUS')
O=np.ctypeslib.ndpointer(np.uint32,flags='C_CONTIGUOUS')
lib.coefficients.argtypes=[ct.c_int]*3+[I,I,O]
lib.coefficients.restype=None

def low(k):
    assert 0<=k<=9
    return (0,0,1,3,8,16,26,39,54,71)[k]

def configurations(k,F,t,first=0):
    if not k:
        if t==0:yield ()
        return
    for i in range(max(first,t-(k-1)*F+comb(k-1,2)),min(F-k+1,(t-comb(k,2))//k)+1):
        for suffix in configurations(k-1,F,t-i,i+1):yield (i,)+suffix

def ops(k,t):
    # A local single-particle row is z^(d+r) partial^r, r=0,1,2.
    # No non-minimal row can be raised by more than the excess degree
    # above the lowest sum of k distinct displacements.
    excess=t-low(k)
    assert k in (6,7,8,9) and excess>=0
    D=(k-1)//3-1+excess
    rows=[(d,r) for d in range(-2,D+1) for r in range(3) if d+r>=0]
    def go(i,need,total):
        if not need:
            if not total:yield ()
            return
        for j in range(i,len(rows)-need+1):
            if sum(d for d,r in rows[j:j+need])>total:break
            for tail in go(j+1,need-1,total-rows[j][0]):yield (rows[j],)+tail
    return list(go(0,k,t-k*(k-1)))

def exact(k,labels,rows):
    # Two permutations fix the third once the output powers are prescribed.
    assert factorial(k)**2*(2*k-2)**(2*k)<2**127
    raw=np.empty((len(labels),len(rows),4),dtype=np.uint32)
    lib.coefficients(k,len(labels),len(rows),np.ascontiguousarray(labels,dtype=np.int32),
                     np.ascontiguousarray(rows,dtype=np.int32),raw)
    vals=raw[:,:,3].view(np.int32).astype(object)
    for j in (2,1,0):
        vals=vals*(1<<32)+raw[:,:,j].astype(object)
    return vals

def piv(X,split=False):
    out={};ii=[]
    for i,row in enumerate(X):
        v=row.astype('int64')%P
        while np.any(v):
            j=int(np.argmax(v!=0))
            if j not in out:
                out[j]=v*pow(int(v[j]),-1,P)%P
                ii.append(i);break
            v=(v-v[j]*out[j])%P
        if len(out)==X.shape[1]:break
    return out if split else ii

def null(X):
    n=X.shape[1];u=piv(X,True)
    free=sorted(set(range(n))-u.keys())
    A=np.zeros((n,len(free)),np.int64)
    for i,j in enumerate(free):A[j,i]=1
    for j in sorted(u,reverse=True):A[j]=(-u[j]@A)%P
    return A

def inverse(A):
    n=len(A);V=np.column_stack((A,np.eye(n,dtype='int64')))
    for i in range(n):
        j=i+int(np.nonzero(V[i:,i])[0][0])
        V[[i,j]]=V[[j,i]]
        V[i]=V[i]*pow(int(V[i,i]),-1,P)%P
        col=V[:,i].copy();col[i]=0
        V=(V-col[:,None]*V[i])%P
    assert np.array_equal(V[:,:n],np.eye(n))
    return V[:,n:]

