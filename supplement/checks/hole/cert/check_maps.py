"""Independent exact comparisons with direct Slater arithmetic.
Does not enter the proof. Checks the Laurent order, normalization and signs.
"""
from itertools import combinations
from functools import lru_cache
from math import comb
from collections import defaultdict
import numpy as np
import verify as v
import verify_all as va
import boundary
from upper_low import raise_col
def minimum(n):
    d=([-2,-1,-1]+[j//3-1 for j in range(3,n)])[:n]
    return n*(n-1)+sum(d)
@lru_cache(None)
def disk(n,e):
    assert e>=0
    t=minimum(n)+e
    rows=va.labels(n,e)
    assert all(sum(a for a,r in u)+n*(n-1)==t for u in rows)
    if n in (8,9):
        assert rows==v.ops(n,t)
        M=np.loadtxt(v.here/'local'/f'disk_{n}_{t}.csv',skiprows=1,delimiter=',',dtype=np.int64)
        B=list(map(tuple,M[:,:n].tolist()));X=M[:,n:].astype(object)
    else:
        B=list(v.configurations(n,t,t)) if t>=0 else []
        X=v.exact(n,B,rows)
    return rows,B,X
@lru_cache(None)
def increments(n,r):
    if not n:return [((),1)] if not r else []
    return [((a,)+b,comb(6+a,6)*c) for a in range(r+1) for b,c in increments(n-1,r-a)]
def apply(n,e,step,func):
    src,_,_=disk(n,e)
    dst,B,X=disk(n-step,func[0])
    pos={u:i for i,u in enumerate(dst)}
    A=np.zeros((len(dst),len(src)),dtype=object)
    for j,u in enumerate(src):
        for w,c in func[1](u).items():
            assert int(c)==c
            A[pos[w],j]+=int(c)
    return B,X@A
def direct_gamma(n,e,r):
    _,B,X=disk(n,e)
    m=n-3
    out=defaultdict(int)
    # Keep all columns jointly. Insert the last three orbitals at a common
    # coordinate, then use the binomial series in each distinct free variable.
    for b,x in zip(B,X):
        if sum(b[-3:])-3-7*m+r<0:continue
        for I in combinations(range(n),3):
            a,c,d=[b[i] for i in I]
            h=a+c+d-3-7*m+r
            if h<0:continue
            p=(-1)**((sum(I)-3*m-3)%2)*(c-a)*(d-a)*(d-c)//2
            row=tuple(s for i,s in enumerate(b) if i not in I)
            for q,weight in increments(m,h):
                z=tuple(a+b for a,b in zip(row,q))
                if len(set(z))<m:continue
                out[tuple(sorted(z))]+=x*(p*boundary.sgn(z)*weight)
    return out
def test_gamma(n,e,r):
    Z=direct_gamma(n,e,r)
    # At n=5 the legacy expression misses one degree in rem. Its row
    # selection is exactly shifted by one. No mutation of the old functions.
    q=r+int(n==5)
    B,T=apply(n,e,3,(e+r,lambda u:boundary.contract(u,q)))
    for b,x in zip(B,T):
        y=Z.pop(b,0)
        assert not np.any(x-y),(n,e,r,b,x,y)
    assert not any(np.any(y) for y in Z.values())
    return len(B)*T.shape[1]
def test_raise(n,e,F):
    _,B,X=disk(n,e)
    Z=defaultdict(int)
    for b,x in zip(B,X):
        for i,r in enumerate(b):
            if i+1<n and b[i+1]==r+1:continue
            Z[b[:i]+(r+1,)+b[i+1:]]+=x*(F-r)
    Q,T=apply(n,e,0,(e+1,lambda u:raise_col(u,F)))
    for b,x in zip(Q,T):
        assert not np.any(x-Z.pop(b,0)),(n,e,F,b)
    assert not any(np.any(y) for y in Z.values())
    return len(Q)*T.shape[1]
def run():
    for n,e_max in [(5,2),(7,0),(8,2),(9,3)]:
        w=0;k=0
        for e in range(e_max+1):
            for r in range(-e,(3 if n==5 else e_max)-e+1):
                w+=test_gamma(n,e,r);k+=1
        print('Gamma (last three -> one center)',n,k,'map comparisons,',w,'entries',flush=True)
    for n,e,F in [(8,0,14),(8,1,14),(9,0,16),(9,1,16),(9,2,16)]:
        print('U',n,e,F,test_raise(n,e,F),'entries',flush=True)
    print('Slater and formal calculations agree over the integers.')
if __name__=='__main__':run()
