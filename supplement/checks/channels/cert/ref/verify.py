"""3/7, F=7n-5, N=3n. Self-contained verifier; Python 3.10+, NumPy, C++20.
Compile exact.cpp as specified in README. Do not use python -O.
No Mathematica, CK data, stored wave function, disk of cached matrices or network.
"""
from pathlib import Path
from itertools import accumulate, permutations
from functools import lru_cache
from math import comb, factorial, prod
import sys,ctypes as ct, time
import numpy as np
if not __debug__:raise RuntimeError('Assertions are required.')
P=65521
assert all(P%i for i in range(2,257))
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/('exact.dll' if sys.platform=='win32' else 'exact.so')))
I=np.ctypeslib.ndpointer(np.int32,flags='C_CONTIGUOUS')
O=np.ctypeslib.ndpointer(np.uint32,flags='C_CONTIGUOUS')
lib.ranker.argtypes=[ct.c_int,I,I,I]
lib.solve.argtypes=[ct.c_int,I]
lib.solve.restype=None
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

@lru_cache(None)
def local(t):
    # A coordinate restriction of the full disk image is a necessary test.
    # All labels, even ones outside the global flux, are interpreted literally.
    k=9
    allrows=[x for x in configurations(k,t,t) if all(sum(x[:i])>=low(i) for i in range(1,k))]
    labels=allrows[::(16 if t==74 else 20)]
    seq=ops(k,t)
    Z=exact(k,labels,seq)
    Y=(Z%P).astype('int64')
    h=piv(Y);b=piv(Y[h].T)
    assert len(b)==len(h)
    # Lift all three possible mod-p dependencies in the 74 block to Z.
    # The free rows are 120 times an identity, proving independence over Q.
    U=null(Y)
    R=120
    V=(R*U+P//2)%P-P//2
    assert len(piv(V))==len(seq)-len(h)
    assert not (Z@V.astype(object)).any()
    W=(Y[:,b]@inverse(Y[h][:,b]))%P
    assert not np.any((Y-W@Y[h])%P)
    print('disk degree',t,'tested coordinates',len(labels),'operators',len(seq),
          'rank over Q',len(h),'exact dependencies',V.shape[1],flush=True)
    assert (len(labels),len(seq),len(h))=={71:(63,1,1),72:(91,9,9),74:(202,79,76)}[t]
    return labels,h,W

def basis(N,F,total):
    # Ascending powers, using both ends of the occupation string. At zero
    # and infinity the same lower bounds hold by rotational invariance.
    def lower(k):return low(k) if k<=9 else comb(k,2)
    S=[max(lower(k),total-(N-k)*F+lower(N-k)) for k in range(N+1)]
    def go(m,t):
        if len(m)==N:
            if not t:yield m
            return
        r=N-len(m)
        lo=max((m[-1]+1 if m else 0),S[len(m)+1]-total+t,t-F*(r-1)+comb(r-1,2))
        hi=min(F+1-r,(t-comb(r,2))//r)
        for a in range(lo,hi+1):yield from go(m+(a,),t-a)
    return list(go((),total))

def highest(B):
    # Coefficients of sum_i partial_i in the non-normalized Slater basis.
    ret={}
    for j,m in enumerate(B):
        for i,x in enumerate(m):
            if x and (not i or x-1>m[i-1]):
                ret.setdefault(m[:i]+(x-1,)+m[i+1:],[]).append((j,x))
    rows=sorted(ret.values(),key=lambda e:(e[-1][0],len(e)))
    del ret
    ind=np.array([0]+list(accumulate(map(len,rows))),np.int32)
    m=np.array([v for row in rows for v in row],np.int32)
    del rows
    lib.setup(len(B))
    d=len(B)-lib.ranker(len(ind)-1,ind,m[:,0].copy(),m[:,1].copy())
    X=np.zeros((len(B),d),np.int32)
    if d:
        lib.solve(d,X)
        # Verify sparse substitution exactly modulo P without large arrays.
        for j in range(0,d,5):
            T=X[m[:,0],j:j+5].astype('int64')*m[:,1,None]
            assert not np.any(np.add.reduceat(T,ind[:-1],axis=0)%P)
        assert len(piv(X))==d
    lib.setup(0)
    return X.astype('int64')

def apply(B,X,F,t):
    idx={m:i for i,m in enumerate(B)}
    N=len(B[0]);T=sum(B[0])
    G,h,W=local(t)
    Q=np.eye(X.shape[1],dtype='int64')
    for spectator in configurations(N-9,F,T-t):
        U=np.zeros((len(G),X.shape[1]),np.int64)
        for i,powers in enumerate(G):
            j=idx.get(tuple(sorted(powers+spectator)))
            if j is not None:
                sign=(-1)**sum(x>y for x in powers for y in spectator)
                U[i]=sign*X[j]
        U=U@Q%P
        eq=(U-W@U[h])%P
        if np.any(eq):Q=Q@null(eq)%P
        if not Q.shape[1]:break
    return X@Q%P

def verify(N):
    F=7*(N//3)-5;T=N*F//2
    # The 9th orbital is at least ceil((71+36)/9) = 12.
    Lmax=T-71-sum(range(13,13+N-9))
    assert N in (9,12)
    print('N F Lmax',N,F,Lmax,flush=True)
    start=time.perf_counter()
    for L in range(Lmax+1):
        B=basis(N,F,T-L)
        if not B:continue
        X=highest(B);d=X.shape[1]
        if d:
            X=apply(B,X,F,72-L if N==9 else 74)
        print('L',L,'basis',len(B),'before',d,'after',X.shape[1],
              'elapsed',round(time.perf_counter()-start,1),flush=True)
        assert X.shape[1]==(1 if L==0 else 0)

def small():
    # Direct determinant check on one Vandermonde times an outside Vandermonde.
    seq=ops(6,26)
    assert len(seq)==1
    def single(m):
        @lru_cache(None)
        def step(rows,powers):
            if not rows:return 1
            s=0
            for i,j in enumerate(rows):
                d,r=seq[0][j]
                p=m[6-len(rows)]-d
                if p not in powers:continue
                a=powers.index(p);w=prod(p-t for t in range(r))
                if w:s+=(-1)**(a+i)*w*step(rows[:i]+rows[i+1:],powers[:a]+powers[a+1:])
            return s
        return step(tuple(range(6)),tuple(range(6)))
    def val(x):
        s=0
        for v in permutations(range(6)):
            m=tuple(a-b for a,b in zip(x,v))
            if min(m)<0:continue
            s+=(-1)**sum(v[i]>v[j] for i in range(6) for j in range(i+1,6))*single(m)
        return s
    labels=[(0,1,2,5,8,10),(0,1,2,6,7,10)]
    chi=[val(x) for x in labels]
    jain=exact(6,labels,seq)[:,0].tolist()
    print('Six-electron columns at p=1,2:',chi,jain,flush=True)
    assert chi==[1440,-10080] and jain==[407952,-2719776]
    assert [56662*u+8499*v for u,v in (chi,jain)]==[-4076640,0]

if __name__=='__main__':
    small()
    for n in (9,12):verify(n)
    print('All exact tests passed.')

