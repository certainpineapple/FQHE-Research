"""D(11,119), first-three exponent sum < 5. Exact rank certificate.
Run python trimer.py from this directory or any other, Python assertions enabled.
No DLL required. Two transfer constructions and two primes.
"""
import crosscheck as cc
from form_rows import labels,shifts,sk,wedge3
import ward_rows as wr
from math import isqrt
from collections import defaultdict
from pathlib import Path
import numpy as np
if not __debug__:raise RuntimeError('assertions required')
here=Path(__file__).resolve().parent
def data():
    with np.load(here/'trimer119.npz',allow_pickle=False)as f:
        X=f['X'].astype(np.int64);J=f['piv'].astype(np.int64)
    assert X.shape==(1077,11) and J.shape==(1077,)
    assert np.all(X.sum(axis=1)==119) and np.all(X[:,:3].sum(axis=1)<5)
    assert len(set(map(int,J)))==1077 and min(J)>=0 and max(J)<1196
    assert X.min()>=0 and np.all(np.diff(np.sort(X,axis=1),axis=1)>0)
    assert len(labels(11,6))==1196 and sk(11)+6==119
    cc.audit_labels(11,6)
    return list(map(tuple,X.tolist())),J
def reconstruct(X,p,method):
    by=[defaultdict(dict)for _ in range(12)]
    for x in X:
        for n in range(12):
            assert sk(n)==cc.base(n)
            e=sum(x[:n])-sk(n)
            assert 0<=e<=6
            M=by[n][e]
            M.setdefault(x[:n],len(M))
    V={0:np.array([[1]],np.int64)}
    for n in range(1,12):
        U={}
        for e,M in by[n].items():
            width=len(labels(n,e))
            Y=np.zeros((len(M),width),np.int64)
            links=defaultdict(list)
            for x,i in M.items():
                b=sum(x[:-1])-sk(n-1)
                links[b].append((i,by[n-1][b][x[:-1]]))
            W=(shifts(n,e,max(links))[0]if method==0 else cc.edges(n,e,links))
            for b,items in links.items():
                A=np.array(W[b],np.int64)
                if not len(A):continue
                r,s,c=A.T
                assert (np.diff(r)>=0).all()
                I=np.flatnonzero(np.r_[True,np.diff(r)!=0])
                assert int(np.max(np.diff(np.r_[I,len(r)])))*int(max(abs(c)))*p<2**63
                i,j=np.array(items).T
                for u in range(0,len(i),32):
                    h=V[b][j[u:u+32]][:,s]*c
                    H=np.add.reduceat(h,I,axis=1)
                    Y[np.ix_(i[u:u+32],r[I])]=H%p
            U[e]=Y
        V=U
    assert list(by[11][6])==X
    return V[6]
def rank(A,p):
    # Integer division-free pivot check, possibly exchanging rows.
    n=len(A)
    assert A.shape==(n,n) and A.dtype==np.int64
    assert 2*p*p<2**63
    for i in range(n):
        j=i+np.flatnonzero(A[i:,i])[0]
        if j!=i:A[[i,j]]=A[[j,i]]
        B=A[i+1:,i:]
        if B.size:
            y=B[:,0].copy()
            B[:]=(A[i,i]*B-y[:,None]*A[i,i:])%p
    assert np.all(np.diag(A))
def verify():
    X,J=data()
    W=list(wr.rows(11,6))
    M=np.zeros((len(W),1196),np.int64)
    for j,(_,r)in enumerate(W):
        for i,z in r.items():M[j,i]=z
    C=np.setdiff1d(np.arange(1196),J)
    assert len(C)==119
    for method,p in enumerate((65521,131071)):
        assert all(p%i for i in range(2,isqrt(p)+1))
        A=reconstruct(X,p,method)
        # Check the complete Ward product too. The proof of the Ward
        # identity for EVERY output row is algebraic (paper 32, eq. 8).
        assert 1196*p*int(np.max(abs(M)))<2**63
        assert not np.any((A@M.T)%p)
        assert len(wr.elim([{i:int(v) for i,v in enumerate(m) if v} for m in M[:,C]],p))==119
        rank(A[:,J].copy(),p)
        cc.msg('prime',p,'transfer',method,'forbidden rank 1077, Ward rank 119')
    cc.msg('TRIMER PASS: D(11,119) intersect p3>=2 is zero')
if __name__=='__main__':verify()

