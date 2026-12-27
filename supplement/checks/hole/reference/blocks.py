"""Finite-field certificates for the original H_{<=9}; no extra projectors.
Run from this directory with assertions, NumPy and the C++20 DLL in README.
The local matrices are the raw integer tables of the Hamiltonian.
"""
from functools import lru_cache
from itertools import accumulate
from math import comb
import numpy as np
import verify as v
from cert15 import data,null
P=v.P
if not __debug__:raise RuntimeError("Enable Python assertions.")
S=[0,0,1,3,8,16,26,39,54,71,91,113,137]
def labels(k,F,t,low):
    # All increasing Slater tuples, with the stated prefix conditions at both poles.
    lo=[max(low[i],t-(k-i)*F+low[k-i]) for i in range(k+1)]
    def visit(a,r):
        i=len(a);j=k-i
        if not j:
            if r==0:yield a
            return
        first=max(a[-1]+1 if a else 0,lo[i+1]-t+r,r-(j-1)*F+comb(j-1,2))
        last=min(F-j+1,(r-comb(j,2))//j)
        for b in range(first,last+1):yield from visit(a+(b,),r-b)
    return list(visit((),t)) if k*F>=t+low[k] and t>=low[k] else []

def derivative(B):
    ret={}
    for j,m in enumerate(B):
        for i,x in enumerate(m):
            if x and (not i or x>m[i-1]+1):
                ret.setdefault(m[:i]+(x-1,)+m[i+1:],[]).append((j,x))
    rows=sorted(ret.values(),key=lambda row:(row[-1][0],len(row)))
    del ret
    offsets=np.array([0]+list(accumulate(map(len,rows))),np.int32)
    pts=np.array([w for row in rows for w in row],np.int32)
    del rows
    v.lib.setup(len(B))
    d=len(B)-v.lib.ranker(len(offsets)-1,offsets,pts[:,0].copy(),pts[:,1].copy())
    X=np.zeros((len(B),d),np.int32)
    if d:v.lib.solve(d,X)
    v.lib.setup(0)
    return X,offsets,pts

@lru_cache(None)
def disk(k,t):
    G,Y=data(k,t)
    I=v.piv(Y)
    W=Y@v.inverse(Y[I])%P
    return G.tolist(),I,W
def mm(X,Y):
    # Unsigned residues. Any partial sum has magnitude below 2^53.
    # Every product and every addition is exact even in binary64.
    # The block below may also be replaced by (X.astype(np.int64)@Y)%P.
    assert X.shape[1]*P**2 < (1<<53)
    assert (not X.size or (int(X.min())>=0 and int(X.max())<P))
    assert (not Y.size or (int(Y.min())>=0 and int(Y.max())<P))
    return (X.astype('float64')@Y.astype('float64')).astype('int64')%P

def local_tests(B,F,X,checks):
    n=len(B[0]);t=sum(B[0])
    idx={a:i for i,a in enumerate(B)}
    Q=np.eye(X.shape[1],dtype=np.int64)
    for k,l in checks:
        if not Q.shape[1]:break
        if t-l<comb(n-k,2) or t-l>(n-k)*F-comb(n-k,2):continue
        G,I,W=disk(k,l)
        for a in v.configurations(n-k,F,t-l):
            if not Q.shape[1]:break
            rows=[];z=[];si=[]
            for i,m in enumerate(G):
                j=idx.get(tuple(sorted(m+list(a))))
                if j is not None:
                    rows.append(i);z.append(j)
                    si.append((-1)**sum(x>y for x in m for y in a))
            if not rows:continue
            A=np.zeros((len(G),Q.shape[1]),np.int64)
            A[rows]=mm(X[z],Q)*np.array(si)[:,None]%P
            E=(A-mm(W,A[I]))%P
            if E.any():
                for p in range(0,len(E),128):
                    if not Q.shape[1]:break
                    if p==0:K=np.eye(Q.shape[1],dtype=np.int64)
                    L=mm(E[p:p+128],K)
                    if L.any():
                        Z=null(L)
                        Q=mm(Q,Z);K=mm(K,Z)
    R=np.empty((len(B),Q.shape[1]),np.int64)
    for i in range(0,len(B),2000):R[i:i+2000]=mm(X[i:i+2000],Q)
    return R

def solve(B,F,checks):
    X,ind,pt=derivative(B)
    d=X.shape[1]
    Z=local_tests(B,F,X,checks) if d else X.astype('int64')
    del X
    # Recheck the surviving generators against every derivative equation.
    for i in range(0,Z.shape[1],6):
        w=Z[pt[:,0],i:i+6]*pt[:,1,None]
        assert not np.any(np.add.reduceat(w,ind[:-1],axis=0)%P)
    return d,Z
def primary(k,t):
    F=t-S[k-1]
    B=labels(k,F,t,S[:k]+[t])
    if not B:return [],np.empty((0,0),np.int64)
    d,Z=solve(B,F,[(9,74)])
    print('primary',k,t,'cap',F,'rows',len(B),'derivative',d,'after 9/74',Z.shape[1],flush=True)
    return B,Z

def spread(B,X,C,F):
    # Degree-raising generator. The input and output have the same flux F.
    dest={a:i for i,a in enumerate(C)}
    Z=np.zeros((len(C),X.shape[1]),np.int64)
    if not X.shape[1]:return Z
    for i,m in enumerate(B):
        for j,x in enumerate(m):
            if x<F and (j+1==len(m) or x+1<m[j+1]):
                u=dest.get(m[:j]+(x+1,)+m[j+1:])
                if u is not None:Z[u]+=(F-x)*X[i]
    return Z%P

def at(b,x,j,c):
    G=np.array(b)
    return len(v.piv(x[G[:,:j].sum(axis=1)<=c]))
def check_primary():
    for k,t in [(10,89),(10,90),(11,112),(12,136)]:
        assert primary(k,t)[1].shape[1]==0
    B,Z=primary(11,113)
    assert at(B,Z,9,72)==Z.shape[1]==3
    B=[];X=np.empty((0,0),np.int64)
    for t in range(137,141):
        C,Y=primary(12,t)
        if t<140:
            lim=71 if t==137 else 72
            assert at(C,Y,9,lim)==Y.shape[1]
            print('leading form detected by 9-particle sums <=',lim,flush=True)
        # A more convenient universal raising generator is at F=37.
        # For the first four sectors only, cap t-113 never exceeds 27.
        W=np.column_stack([Y,spread(B,X,C,37)])
        rank=at(C,W,6,[26,26,27,28][t-137])
        print('12-variable degree',t,'full',W.shape[1],'prefix rank',rank,flush=True)
        assert rank==W.shape[1]
        if t==137:assert rank==1
        B,X=C,W

if __name__=='__main__':check_primary()

