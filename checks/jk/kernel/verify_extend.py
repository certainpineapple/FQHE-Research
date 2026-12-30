"""Independent implementation of the upper-bound reconstruction in the ten-body proof in Paper XII.
Input only: the 522 coefficient arrays from the source deletion formula
and modular lower minors on joint generator spaces. For the upper bound on
the ten-particle input and joint rank 426, see verify_rows.py.
"""
from pathlib import Path
from functools import lru_cache
import numpy as np
import tempfile,gc,psutil,time
import ward_joint as source
from flint import nmod_mat
P=65521
start=time.monotonic()
def log(*a):
    print(round(time.monotonic()-start,1),psutil.Process().memory_info().rss//2**20,'MiB',*a)
def f(k):return max(source.base(k),0)
@lru_cache(maxsize=4000)
def coords(k,t,D):
    # The jth lowest hex digit equals the jth smallest power.
    if k==0:return np.array([0] if t==0 else [],dtype=np.int64)
    if D<0 or t<0 or t>D*k:return np.empty(0,dtype=np.int64)
    assert D<16 and k<=13
    bins=[coords(k-1,t-i,i)+(i<<(4*k-4)) for i in range((t+k-1)//k,min(D,t-f(k-1))+1)]
    return np.concatenate(bins) if bins else np.empty(0,dtype=np.int64)
def CO(k,t,D):
    key=coords(k,t,D)
    if k>=11:coords.cache_clear()
    return key
def null(A):
    K=np.eye(A.shape[1],dtype=np.int64)
    for j in range(0,len(A),1600):
        R=(A[j:j+1600].astype(np.int64)@K)%P
        if R.any():
            V,d=nmod_mat(R.tolist(),P).nullspace()
            K=K@np.asarray(V.tolist(),dtype=np.int64)[:,:d]%P
        if K.shape[1]==0:break
    return K
def right(A,K):
    B=np.empty((len(A),K.shape[1]),dtype=np.uint16)
    for i in range(0,len(A),1024):B[i:i+1024]=(A[i:i+1024].astype(np.int64)@K)%P
    return B
def act(k,t,D,A,op):
    # compressed D, E_D or multiplication by the first power sum
    direction=1 if op=='D' else -1
    x=CO(k,t,D)
    y=CO(k,t-direction,D)
    assert len(x)==len(A)
    width=A.shape[1]
    out=np.empty((len(y),width),dtype=np.uint16)
    if not len(x):out.fill(0);return out
    for pos in range(0,len(y),1536):
        q=y[pos:pos+1536]
        B=np.zeros((len(q),width),dtype=np.int64)
        last=np.full(len(q),-100)
        mult=np.zeros(len(q),dtype=np.int64)
        for j in (range(k) if op=='D' else reversed(range(k))):
            a=(q>>(4*j))&15
            mult=np.where(a==last,mult+1,1); last=a
            if 0<=j+direction<k:diff=a!=((q>>(4*(j+direction)))&15)
            else:diff=True
            h=np.flatnonzero(diff&(a<D if op=='D' else a>0))
            v=q[h]+direction*(1<<(4*j))
            ix=np.searchsorted(x,v)
            ok=x.take(ix,mode='clip')==v
            h=h[ok];ix=ix[ok]
            weight=(a[h]+1 if op=='D' else (D+1-a[h] if op=='E' else 1))*mult[h]
            B[h]+=A[ix]*weight[:,None]
        out[pos:pos+len(q)]=B%P
    return out
def solve(k,t,c,b):
    h=2*t-k*c; assert h>0
    n=b.shape[1]
    steps=k*c-t+1
    assert steps>=1 and n
    index=[]
    # Explicitly place the temporary stream inside this review folder.
    with tempfile.TemporaryFile(dir=Path(__file__).resolve().parent) as out:
        for i in range(1,steps+1):
            b=act(k,t+i-2,c,b,'E')
            index.append((out.tell(),b.shape))
            b.tofile(out)
        H=np.zeros_like(b)
        for i in range(steps,0,-1):
            where,dim=index.pop()
            out.seek(where)
            B=np.fromfile(out,dtype=np.uint16,count=dim[0]*dim[1]).reshape(dim)
            assert B.shape==H.shape
            H=((B.astype(np.int64)-H)*pow(i*(h+i-1),-1,P)%P).astype(np.uint16)
            if i>1:H=act(k,t+i-1,c,H,'D')
    return H
def shell(k,t,T,U,after_exchange,target):
    D=t-f(k-1);m=t-T;c=m-1
    assert m>=1 and 2*t>k*c
    keys=CO(k,t,D)
    F=U
    l=CO(k-1,T,T-f(k-2))
    assert len(l)==len(F)
    G=np.zeros((len(keys),F.shape[1]),dtype=np.uint16)
    for j in range(m,D+1):
        a,b=np.searchsorted(keys,[j<<(4*k-4),(j+1)<<(4*k-4)])
        assert np.array_equal(keys[a:b]-(j<<(4*k-4)),CO(k-1,t-j,j))
        G[a:b]=F[:b-a]
        if j<D:
            F=act(k-1,t-j,t-j-f(k-2),F,'D')
            r=len(CO(k-1,t-j-1,t-j-1-f(k-2)))
            F=((F[:r].astype(np.int64)*(-pow(j+1,-1,P)))%P).astype(np.uint16)
    # Exchange of the marked power m with all larger powers.
    h=l[l>>((k-2)*4)>m]
    if len(h):
        low=(h[:,None]>>(4*np.arange(k-1,dtype=np.int64)))&15
        powers=np.sort(np.column_stack((low,np.full(len(h),m))),axis=1)
        index=powers@(1<<(4*np.arange(k,dtype=np.int64)))
        assert int(index[-1]) >= 1<<(4*k-4)
        where=np.searchsorted(keys,index)
        ok=keys.take(where,mode='clip')==index
        R=U[-len(h):].astype(np.int64)
        R[ok]-=G[where[ok]]
        G=right(G,null(R))
        del R
    assert G.shape[1]==after_exchange,(k,t,G.shape)
    cnt=len(CO(k,t,c))
    log('exchange',k,t,'whole,lower,parameters',len(G),cnt,G.shape[1])
    if G.shape[1]:
        if cnt:
            B=act(k,t,D,G,'D')[:len(CO(k,t-1,c))]
            G[:cnt]=solve(k,t,c,((-B.astype(np.int64))%P).astype(np.uint16))
        G=right(G,null(act(k,t,D,G,'D')))
    assert G.shape[1]==target,(k,t,G.shape,target)
    log('HW upper',k,t,target)
    return G
def nextdegree(k,t,A):
    D=t-f(k-1)
    U=np.zeros((len(CO(k,t-1,D)),A.shape[1]),np.uint16)
    U[:len(A)]=A
    return act(k,t-1,D,U,'M')

@lru_cache(maxsize=None)
def compact(k,t):
    e=t-source.base(k);D=t-f(k-1); n=2*len(source.labels(k,e))
    if k==1:return np.array(source.joint(k,e,0).tolist(),dtype=np.uint16)
    m=(2*t+k-1)//k
    A=np.zeros((len(CO(k,t,D)),n),dtype=np.uint16)
    def apply(B,v):
        out=np.empty((len(B),n),dtype=np.uint16)
        for side,U,L in zip('DJ',np.hsplit(B,2),np.hsplit(out,2)):
            M=source.lin(k,e,v,side,2)
            if M.nrows() and M.ncols():
                C=np.array(M.tolist(),dtype=np.int64)%P
                assert C.shape[0]<2**27
                for start in range(0,len(U),360):
                    L[start:start+360]=U[start:start+360]@C%P
            else:L.fill(0)
            if source.retained.cache_info().currsize>4000 or source.lin.cache_info().currsize>24:source.cleanup()
        return out
    i=len(CO(k,t,m-1)) if m else 0
    for j in range(m,D+1):
        r=len(CO(k-1,t-j,j))
        if r:A[i:i+r]=apply(compact(k-1,t-j)[:r],t-j-source.base(k-1))
        i+=r
    assert i==len(A)
    if m and len(CO(k,t,m-1)):
        v=len(CO(k,t-1,m-1))
        b=-act(k,t,D,A,'D')[:v].astype(np.int64)
        if t>f(k):b+=apply(compact(k,t-1)[:v],-1)
        A[:len(CO(k,t,m-1))]=solve(k,t,m-1,(b%P).astype(np.uint16))
    if k>=9:log('compact',k,t,A.shape)
    return A

def input10():
    A=compact(10,50);compact.cache_clear()
    log('reconstructed coefficients',A.shape)
    assert np.array_equal(np.array([sum(x<<(4*i) for i,x in enumerate(s)) for s in source.terms(10,50,15)]),CO(10,50,15))
    source.joint_coeff.cache_clear();source.idx.cache_clear();source.terms.cache_clear()
    source.cleanup();gc.collect()
    I=source.piv(A[::8])
    assert len(I)==426
    out=A[:,I].astype(np.uint16)
    del A
    log('input rank lower',len(I))
    for k,e,total in [(11,0,6),(11,1,24),(12,0,2),(12,1,18),(13,0,6)]:
        assert source.rank(source.joint(k,e,0))==total==2*len(source.labels(k,e))
        log('whole generating space',k,e,total)
    source.cleanup();source.joint.cache_clear();gc.collect()
    return out
def verify():
    T=input10()
    shell(11,57,50,T,0,0)
    W=shell(11,58,50,T,6,6)
    for t,ex,rank in [(59,22,18),(60,155,74)]:
        W=np.column_stack((nextdegree(11,t,W),shell(11,t,50,T,ex,rank)))
    del T
    assert W.shape[1]==98
    shell(12,70,60,W,1,0)
    U=shell(12,71,60,W,16,2)
    V=np.column_stack((nextdegree(12,72,U),shell(12,72,60,W,74,16)))
    assert V.shape[1]==18
    del U,W
    for t,ex,rank in [(84,3,0),(85,12,0),(86,18,6)]:
        shell(13,t,72,V,ex,rank)
if __name__=='__main__':verify()
