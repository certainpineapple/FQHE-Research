"""Deterministic characteristic-zero row-dependence certificate for D(13,174).

The inputs consist only of 12943 forbidden monomials, selected pivot indices
and 38 integer relations. No cached determinant images or elimination data.
Run with Python assertions enabled. The companion library check.cpp has no
external C++ dependencies.
"""
from pathlib import Path
import sys,os,time,gzip,math,ctypes as ct
from collections import defaultdict
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
import numpy as np
from form_rows import labels,shifts,sk,bk,wedge3
import ward_rows as wr
if not __debug__:raise RuntimeError("Do not use python -O")
HERE=Path(__file__).resolve().parent
P=65521
assert all(P%i for i in range(2,257))
lib=ct.CDLL(str(HERE/('check.dll'if sys.platform=='win32'else 'check.so')))
I,V=ct.c_int,ct.c_void_p
lib.lu0.argtypes=[I,I,V,V,V];lib.lu0.restype=I
lib.gather.argtypes=[I,V,I,I,I,I,V,V]
lib.reverse.argtypes=[I,V,I,I,I,I,I,V,V,V]
lib.copyreduce.argtypes=[I,I,I,V,V]
lib.normalize.argtypes=[I,I,V]
for fn in (lib.gather,lib.reverse,lib.copyreduce,lib.normalize):fn.restype=None
clock=time.perf_counter
start=clock()
def note(*a):print(round(clock()-start,2),*a,flush=True)
def norm(A):
    assert A.flags.c_contiguous and A.dtype==np.float64
    lib.normalize(*A.shape,A.ctypes.data)
    return A
def rank_square(A):
    # All leading principal minors in the indicated order have to be units.
    # L,U are diagonal block inverses. The update uses only integer operations
    # of absolute size <= 384*65521^2+65521 < 2^53, exact in binary64.
    n=len(A);bsize=384
    assert A.flags.c_contiguous and A.shape==(n,n) and A.dtype==np.uint16
    for a in range(0,n,bsize):
        b=min(n,a+bsize); k=b-a
        L=np.zeros((k,k));U=np.zeros((k,k))
        z=lib.lu0(k,n,A[a:,a:].ctypes.data,L.ctypes.data,U.ctypes.data)
        assert z==0,('zero pivot',a+z)
        if b==n:break
        X=norm(L@A[a:b,b:].astype(np.float64))
        Y=norm(A[b:,a:b].astype(np.float64)@U)
        for i in range(b,n,512):
            j=min(i+512,n)
            C=A[i:j,b:]-Y[i-b:j-b]@X
            assert C.flags.c_contiguous and C.dtype==np.float64
            lib.copyreduce(j-i,n-b,n,C.ctypes.data,A[i:,b:].ctypes.data)
        if a%(8*bsize)==0:note('rank checked through',b)
    note('selected square invertible mod',P,n)
def read():
    with np.load(HERE/'h13_test.npz',allow_pickle=False)as z:
        X=z['X'].astype(np.int64);J=z['piv'].astype(np.int64)
    assert X.shape==(12943,13) and J.shape==(12943,)
    assert len(set(J))==12943 and min(J)>=0 and max(J)<15312
    assert np.min(X)>=0 and np.all(np.diff(np.sort(X,axis=1),axis=1)>0)
    assert np.all(X.sum(axis=1)==174)
    L=[0]+[math.comb(m,2)+min(3*c*c-(2*m+1)*c+m*(m-1)
                  for c in range(m//2+1))for m in range(1,14)]
    assert L==[bk(k)for k in range(14)] and L[-1]==174
    assert np.all((X.cumsum(1)<np.array(L[1:])).any(1))
    root=tuple(np.diff(L))
    assert root==(0,1,4,7,8,11,14,15,18,21,22,25,28)
    paths=[tuple(map(int,x)) for x in X]
    assert len(set(paths))==len(paths)
    assert sk(13)==164 and len(labels(13,10))==15312
    for m in range(1,14):
        a=X[:,:m].sum(1)-sk(m)
        assert min(a)>=0 and max(a)<=10
    note('forbidden prefixes',len(paths),'root',root)
    return paths,J,root
def test_edges(T,n,m):
    assert T.flags.c_contiguous and T.dtype==np.int32 and T.shape[1]==3
    assert len(T)>0 and np.min(T[:,:2])>=0
    assert max(T[:,0])<n and max(T[:,1])<m
    assert np.max(abs(T[:,2]))<2**30
    assert int(np.bincount(T[:,0]).max())*(P-1)**2<2**53
def forward(paths,J):
    # r[k,e] is the list of different ordered prefixes, with reverse index.
    r=[defaultdict(dict)for _ in range(14)]
    for x in paths:
        s=0
        for k in range(14):
            if k:s+=x[k-1]
            g=r[k][s-sk(k)]
            g.setdefault(x[:k],len(g))
    U={0:np.ones((1,1),np.uint16)}
    for k in range(1,14):
        W={}
        for e,group in r[k].items():
            by=defaultdict(list)
            for x,i in group.items():
                v=x[:-1];q=sum(v)-sk(k-1)
                by[q].append((i,r[k-1][q][v]))
            T,_=shifts(k,e,max(by))
            n=len(labels(k,e))
            out=np.empty((len(group),n if k<13 else len(J)),np.uint16)
            for q,pairs in by.items():
                D=T[q];old=U[q]
                test_edges(D,n,old.shape[1])
                for a in range(0,len(pairs),512):
                    dest,src=map(np.array,zip(*pairs[a:a+512]))
                    B=np.ascontiguousarray(old[src].T)
                    h=len(src);res=np.zeros((n,h),np.float64)
                    lib.gather(len(D),D.ctypes.data,n,h,B.shape[0],h,B.ctypes.data,res.ctypes.data)
                    out[dest]=res.T if k<13 else res[J].T
            W[e]=out
            wedge3.cache_clear()
        U=W
        if k>=10:note('forward',k,sum(len(g)for g in W.values()))
    assert list(r[13][10])==paths
    return U[10]
def verify_low():
    paths,J,root=read()
    A=forward(paths,J)
    rank_square(A)
if __name__=='__main__' and sys.argv[1:]==['low']:verify_low()

def check_extra(paths,Y):
    # Exact integer arithmetic using enough low words to exceed a rigorous
    # a priori bound for all outputs after expansion in three permutations.
    h=max(abs(x)for x in Y.flat)
    bound=math.factorial(13)**3*200**26*15312*h//13**26+1
    words=(bound.bit_length()+1+31)//32
    assert (1<<(32*words-1))>bound
    note('coefficient height',h.bit_length(),'bits, verification words',words)
    V=np.empty((1,15312,Y.shape[1],words),np.uint32)
    t=Y.copy()
    for a in range(words):
        V[0,:,:,a]=np.array(t%(1<<32),np.uint32)
        t//=1<<32
    V={10:V}
    groups={10:{():0}}
    for k in range(13,0,-1):
        lower=defaultdict(dict)
        edges=defaultdict(set)
        for x in paths:
            e=sum(x[:k])-sk(k);q=sum(x[:k-1])-sk(k-1)
            i=groups[e][x[k:]]
            v=lower[q]
            j=v.setdefault(x[k-1:],len(v))
            edges[e,q].add((i,j))
        assert sum(map(len,edges.values()))==sum(map(len,lower.values()))
        W={q:np.zeros((len(v),len(labels(k-1,q)),Y.shape[1],words),np.uint32)for q,v in lower.items()}
        for e,Q in V.items():
            T,_=shifts(k,e,max(q for ee,q in edges if ee==e))
            for q,B in W.items():
                if (e,q)not in edges:continue
                G=np.array(sorted(edges[e,q]),np.int32)
                D=T[q]
                test_edges(D,Q.shape[1],B.shape[1])
                assert G.min()>=0 and G[:,0].max()<len(Q) and G[:,1].max()<len(B)
                lib.reverse(len(D),D.ctypes.data,Q.shape[1],B.shape[1],Y.shape[1],words,
                            len(G),G.ctypes.data,Q.ctypes.data,B.ctypes.data)
            wedge3.cache_clear()
        V=W;groups=lower
        if k>=11:note('reverse',k)
    assert len(groups[0])==len(paths) and not np.any(V[0])
    note('batch of integer relations verified on',len(paths),'rows, including root')
def verify_upper():
    paths,J,root=read()
    with gzip.open(HERE/'extra13.txt.gz','rt',encoding='ascii') as handle:
        Y=np.array([[int(x)for x in row.split()]for row in handle],object).T
    assert Y.shape==(15312,38)
    W=list(wr.rows(13,10)); assert len(W)==2369
    proj=sorted(set(range(15312))-set(J))
    R=[{i:x[i]for i in proj if i in x}for _,x in W]
    assert len(wr.elim(R))==2331
    for vector in Y.T:
        R.append({i:vector[i]%P for i in proj if vector[i]%P})
    assert len(wr.elim(R))==2369
    note('Ward rank 2331, extended rank 2369 on complementary columns')
    for i in range(0,38,6):check_extra(paths+[root],Y[:,i:i+6])
if __name__=='__main__' and sys.argv[1:]!=['low']:
    assert sys.argv[1:] in ([],['upper'])
    if sys.argv[1:]==[]:verify_low()
    verify_upper()
    if sys.argv[1:]==[]:note('PASS: root belongs to forbidden row span over Q, root test at 13 proved')


