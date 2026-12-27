"""Independent Fock-space implementation of the two-/three-body pulse.
Input Jain Slater coefficients reconstructed by pulse12.image.  Both primes.
For the three-body evaluation, work with the replacement at fixed degree first.
"""
import pulse12 as ja
import pairpulse as pa
import pulse_coeff as pu
from itertools import combinations, product
from math import factorial,comb,prod,isqrt
from functools import lru_cache
import numpy as np
from collections import defaultdict
if not __debug__:raise RuntimeError('no -O')
P=65521

def wedge(A):
    # All maximal minors.  Leibniz expansion along the last row.
    n,k,h=A.shape
    G={():np.ones(n,np.int64)}
    for j in range(k):
        D={}
        for b in combinations(range(h),j+1):
            v=np.zeros(n,np.int64)
            for i,x in enumerate(b):
                v+=(-1)**(j-i)*A[:,j,x]*G[b[:i]+b[i+1:]]
            D[b]=v%P
        G=D
    return G

def replacement(d,r,h,deg,C):
    # Ordered roles: (r,b) or (r,b,c). The first selected particle is
    # assigned to center 0. Other powers may be small or repeat an unselected
    # center-zero power. This is a partial Laplace expansion, not the full
    # determinant in the outgoing exponents.
    strip={}
    for t in combinations(range(len(C)),h-1):
        if r+sum(t)!=d+h*(h-1)//2:continue
        s=(r,)+t
        u=prod(y-x for x,y in combinations(s,2))*factorial(d)
        a=prod(factorial(y)for y in s)*pow(h,d)
        strip[t]=u*pow(a,-1,P)%P
    pairs=list(combinations(range(C.shape[1]),h-1))
    out=np.zeros(len(pairs),np.int64)
    for t,b in strip.items():
        if h==2:out+=b*C[t[0]]
        else:
            p,q=C[t[0]],C[t[1]]
            out+=b*np.array([(p[u]*q[v]-p[v]*q[u])%P for u,v in pairs])
    return out%P

def readout(B,X,first,rest,h):
    # Columns of remaining jets are (center, internal power).
    t=int(sum(B[0]))
    n=len(first)
    assert first==tuple(range(n)) and np.all(np.diff(B,axis=1)>0)
    assert np.all(B.sum(1)==t) and np.max(B)<32
    C=np.array([[comb(a,r)*pow(z,a-r,P)%P if a>=r else 0 for z,r in rest]
                for a in range(80)],np.int64)
    assert n+len(rest)==B.shape[1]
    y=0
    for r in first:
        pick=(B[:,:n-1]==np.delete(first,r)).all(1)
        L=B[pick,n-1:].astype(np.int64)
        assert np.all(L[:,0]>=n)
        v=X[pick].reshape(-1)
        S=defaultdict(int)
        # Stable rearrangement of selected incoming powers to the front.
        A=[];W=[]
        for J in combinations(range(L.shape[1]),h):
            U=np.delete(L,J,axis=1)
            s=(-1)**(sum(J)-comb(h,2)+n-1-r)
            factor=np.ones(len(L),np.int64)
            for i,j in combinations(J,2):
                factor=factor*(L[:,j]-L[:,i])%P
            if h==3:factor=factor*pow(2,-1,P)%P
            A.append(U);W.append(factor*v*s%P)
        A=np.concatenate(A);W=np.concatenate(W)
        ix=np.argsort(A @ (32**np.arange(A.shape[1])))
        A=A[ix];W=W[ix]
        idx=np.flatnonzero(np.r_[True,(A[1:]!=A[:-1]).any(1)])
        vals=np.add.reduceat(W,idx)%P
        U=A[idx]
        d=t-sum(first)+r-comb(h,2)-U.sum(1)
        assert min(d)>=0 and max(d)+h*(h-1)//2<80
        remaining=U.shape[1]
        cols=tuple(range(len(rest)))
        adj=list(combinations(cols,h-1))
        outs=np.zeros((max(d)+1,len(adj)),np.int64)
        for a in set(d):outs[a]=replacement(int(a),r,h,n,C)
        # Order of the rows is [remaining, new]. Six or seven old rows.
        backwards=(-1)**((h-1)*remaining)
        for b in range(0,len(U),4096):
            z=slice(b,b+4096)
            G=wedge(C[U[z]])
            W=vals[z]
            yy=np.zeros(len(W),np.int64)
            for i,I in enumerate(adj):
                J=tuple(j for j in cols if j not in I)
                sig=(-1)**(sum(J)-comb(remaining,2))
                yy+=sig*G[J]*outs[d[z],i]
            y+=backwards*int(W@(yy%P))
        pu.msg('Fock',len(first),len(rest),h,'power',r,len(U),y%P)
    return y%P

def run(p):
    global P
    assert all(p%i for i in range(2,isqrt(p)+1)) and p<2**18
    P=pu.p=pa.p=ja.p=p
    B=ja.paths()
    assert len(B)==15251 and len(set(B))==len(B)
    X=ja.image(B)
    B=np.array(B,np.int64)
    J=(0,1,2,3);H=(0,1,2)
    trip=readout(B,X,J,list(product((1,3),J)),3)
    pair=readout(B,X,J,list(product([1],(0,1,2,3,5,8,10,13))),2)
    C,y=pa.pairshape()
    paired=readout(C,y,H,list(product([1],H)),2)
    pu.msg('Fock results',p,trip,pair,paired)
    assert min(trip,pair,paired)>0
    if p==65521:assert (trip,pair,paired)==(2935,13760,32750)
    else:
        pu.matrix3.cache_clear()
        assert trip==int(next(pu.evals(pu.collect(B,X,137),[3]))[0])
        assert pair==pa.coupling(B,X,J,(0,1,2,3,5,8,10,13))
        assert paired==pa.coupling(C,y,H,H)
    pu.msg('independent projector PASS',p)
if __name__=='__main__':
    for prime in (65521,131071):run(prime)

