"""Two-body contact coupling to the 6-electron pair shape and 12-electron Jain shape."""
from pulse12 import paths,image,msg,p
import numpy as np
from math import comb
from itertools import combinations
from collections import defaultdict
def pairshape():
    g=[x for x in combinations(range(12),6) if sum(x)==31 and sum(x[:3])>=5 and sum(x[:4])>=12]
    X=defaultdict(lambda:[0]*len(g))
    for j,t in enumerate(g):
        for i,a in enumerate(t):
            if a and a-1 not in t:X[t[:i]+(a-1,)+t[i+1:]][j]=a
    A=np.array(list(X.values()),np.int64)
    assert A.shape==(42,43) and g[0]==(0,1,4,7,8,11)
    M=A.copy()
    for i in range(42):
        j=i+np.flatnonzero(M[i:,i+1])[0]
        M[[i,j]]=M[[j,i]]
        u=M[i]*pow(int(M[i,i+1]),-1,p)%p
        M=(M-M[:,i+1:i+2]*u)%p
        M[i]=u
    v=np.r_[1,-M[:,0]]%p
    assert not np.any(A@v%p)
    return np.array(g,np.int64),v
def batchdet(A):
    assert A.dtype==np.int64
    M=A%p
    n=M.shape[1]
    z=np.ones(len(A),np.int64)
    ids=np.arange(len(A))
    for i in range(n):
        j=np.argmax(M[:,i:,i]!=0,axis=1)+i
        M[ids,i],M[ids,j]=M[ids,j].copy(),M[ids,i].copy()
        a=M[:,i,i]
        z=z*np.where(j==i,a,-a)%p
        if i+1<n:
            inv=np.array([pow(int(v),p-2,p) for v in np.unique(a)])
            k=inv[np.unique(a,return_inverse=True)[1]]
            h=M[:,i+1:,i:i+1]*k[:,None,None]%p
            M[:,i+1:,i+1:]=(M[:,i+1:,i+1:]-h*M[:,i:i+1,i+1:])%p
    return z
def weight(d,r,j):
    def f(a,b):return comb(d,a)*comb(d-a,b) if a>=0 and b>=0 and a+b<=d else 0
    return (f(r,j)+f(r,j-1)-f(r-1,j))*pow(2,-d,p)%p
def coupling(B,X,P,Q):
    X=X.reshape(-1)
    x=len(P)-1; y=len(Q)-1
    assert len(X)==len(B) and x+y+2==B.shape[1]
    assert P==tuple(range(x+1))
    result=0
    C=np.array([[comb(i,j)%p for j in Q]for i in range(32)],np.int64)
    for a,r in enumerate(P):
        ids=np.all(B[:,:x]==np.delete(P,a),axis=1)
        U=B[ids,x:].astype(np.int64)
        assert np.all(U[:,0]>max(P))
        v=X[ids].copy()
        W=np.array([[weight(d,r,j)for j in Q]for d in range(64)],np.int64)
        for i,j in combinations(range(y+2),2):
            R=np.delete(U,(i,j),axis=1)
            d=U[:,i]+U[:,j]-1
            A=np.concatenate([C[R],W[d,None,:]],axis=1)
            z=batchdet(A)
            result+=(-1)**(a+i+j-1)*int((z*(U[:,j]-U[:,i])%p)@v)
        msg('partial',a,len(U),result%p)
    return result%p
if __name__=='__main__':
    b,x=pairshape()
    v=coupling(b,x,(0,1,2),(0,1,2))
    msg('pair shape V1',v)
    B=paths();X=image(B)
    c=coupling(np.array(B),X,(0,1,2,3),(0,1,2,3,5,8,10,13))
    msg('Jain V1',c)
    assert v==32750 and c==13760
    msg('PAIR PULSE PASS')

