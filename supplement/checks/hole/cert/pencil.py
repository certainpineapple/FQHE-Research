"""The charge parameter is unrestricted. Certify the two ranks over every residue class."""
from blocks import *
from collections import defaultdict
from pathlib import Path
from itertools import combinations
from flint import nmod_mat
if not __debug__:raise RuntimeError("Assertions required")
low=(0,-2,-1,2,8)
def rk(X):
    return len(v.piv(X)) if X.size else 0
def kn(M):
    X=np.eye(M.shape[1],dtype=np.int64)
    for i in range(0,len(M),512):
        if X.shape[1]==0:break
        T=mm(M[i:i+512]%P,X)
        if not T.any():continue
        A,d=nmod_mat(T.tolist(),P).nullspace()
        V=np.array([[int(A[i,j])for j in range(d)]for i in range(A.nrows())],np.int64)
        assert V.shape==(T.shape[1],d) and not mm(T,V).any()
        X=mm(X,V)
    return X
def rebase(X,K):
    Y=np.empty((len(X),K.shape[1]),np.uint16)
    for i in range(0,len(X),2048):Y[i:i+2048]=mm(X[i:i+2048],K)
    return Y
@lru_cache(None)
def disk10():
    G=np.loadtxt(v.here/'test_rows.csv',dtype=int,delimiter=',')
    X0=np.load(v.here/'ycert.npy',allow_pickle=True)
    R=np.loadtxt(v.here/'d1095_null.csv',delimiter=',',dtype='int64').T
    assert not (X0@R.astype(object)).any() and rk(R.T)==15
    Y=(X0%P).astype(np.int64)
    I=v.piv(Y);J=v.piv(Y[I].T)
    assert len(I)==246==Y.shape[1]-15
    return G,I,Y[:,J]@v.inverse(Y[I][:,J])%P
def take(B,X,t):
    G,I,Y=disk10()
    a=t-95;ix={b:i for i,b in enumerate(B)}
    T=np.zeros((len(G),X.shape[1]),np.int64)
    for j,b in enumerate(G):
        i=ix.get(tuple(sorted(b.tolist()+[a])))
        if i is not None:T[j]=X[i].astype(np.int64)*(-1)**int(sum(b>a))
    return rebase(X,kn((T-Y@T[I])%P))
def topmaps(B,X,s):
    A=[defaultdict(lambda:np.zeros(X.shape[1],np.int64))for i in range(12)]
    n=len(B[0])
    for b,vec in zip(B,X):
        if sum(b[-3:])<s:continue
        x=vec.astype(np.int64)
        for i,j,k in combinations(range(n),3):
            a,c,d=b[i],b[j],b[k]
            if a+c+d<s:continue
            t=b[:i]+b[i+1:j]+b[j+1:k]+b[k+1:]
            A[a+c+d-s][t]+=x*((-1)**(i+j+k)*(c-a)*(d-a)*(d-c))
    return [{b:x%P for b,x in T.items() if (x%P).any()}for T in A]
def truncate(B,X,F,s):
    Y=np.cumsum(np.array(B)[:,::-1],axis=1)
    bad=np.logical_or.reduce([Y[:,k-1]>F*k-low[k]for k in range(1,5)])
    Z=rebase(X,kn(X[bad].astype(np.int64)))
    A=topmaps(B,Z,s)
    R=[x for M in A[2:] for x in M.values()]
    K=kn(np.array(R)) if R else np.eye(Z.shape[1],dtype=np.int64)
    return Z,K,A
def eig(t):
    if t==56:
        G,X=data(8,t)
        B=[tuple(z)for z in G.tolist()]
    else:
        assert t==57
        B=labels(8,16,t,S[:8]+[t])
        d,X=solve(B,16,[(6,26),(7,39)])
        C,Y=data(8,56)
        Z=spread([tuple(z)for z in C.tolist()],Y,B,16)
        X=np.column_stack((X,Z))
    Z,K,_=truncate(B,X,14,38)
    X=mm(Z,K)
    assert rk(X)==X.shape[1]
    return {b:x for b,x in zip(B,X)if x.any()}
def U(D,F):
    A=defaultdict(int)
    for b,x in D.items():
        for i,z in enumerate(b):
            if z==F or (i+1<len(b) and b[i+1]==z+1):continue
            A[b[:i]+(z+1,)+b[i+1:]]+=(F-z)*x.astype(np.int64)
    return {b:x%P for b,x in A.items()if (x%P).any()}
def arr(M,labels,d):
    A=np.zeros((len(labels),d),np.int64)
    for i,b in enumerate(labels):
        if b in M:A[i]=M[b]
    return A%P
def linear_pair(t,B,X):
    Z,K,R=truncate(B,X,21,59)
    assert rk(Z)==Z.shape[1]
    Y=defaultdict(int)
    for b,x in R[0].items():Y[b]+=x
    for b,x in R[1].items():
        for i,z in enumerate(b):
            if i<7 and b[i+1]==z+1:continue
            Y[b[:i]+(z+1,)+b[i+1:]]+=7*x
    Z=R[1]
    W=eig(t-60);m=len(next(iter(W.values())))
    L=U(W,14)
    I=sorted(set(Y)|set(L));J=sorted(set(Z)|set(W))
    Y=mm(arr(Y,I,len(K)),K);Z=mm(arr(Z,J,len(K)),K)
    L=arr(L,I,m);W=arr(W,J,m)
    n=K.shape[1]
    E=kn(np.column_stack((Y,L)))
    A=mm(Z,E[:n]);B=mm(W,E[n:])
    print('t',t,'V11,W8,coupled',n,m,E.shape[1],flush=True)
    assert (n,m,E.shape[1])=={116:(63,34,29),117:(96,45,32)}[t]
    return A,B
def step(A,B,S):
    T=mm(B,S);I=v.piv(T)if T.size else []
    if not I:return kn(A)
    J=v.piv(T[I].T)
    W=mm(T[:,J],v.inverse(T[I][:,J])%P)
    return kn((A-mm(W,A[I]))%P)
def proof(t,A,B):
    n=A.shape[1];d=118-t
    assert n-rk(A)==d
    X=np.eye(n,dtype=np.int64);Y=np.zeros((n,0),np.int64)
    def iterate(V):
        path=[V.shape[1]]
        for k in range(n+1):
            W=step(A,B,V)
            if V.shape[1]==W.shape[1]:
                assert rk(np.column_stack((V,W)))==V.shape[1]
                break
            V=W;path.append(W.shape[1])
        print('chain',path,flush=True)
        return V
    X=iterate(X);Y=iterate(Y)
    assert X.shape[1]==Y.shape[1]==rk(np.column_stack((X,Y)))==7*d
    AX=mm(A,X);BX=mm(B,X)
    assert rk(AX)==rk(BX)==rk(np.column_stack((AX,BX)))==6*d
    print('kernel bound at every parameter',d,flush=True)
def run():
    C=None
    for t in range(113,118):
        B=labels(11,23,t,S[:11]+[t])
        d,Z=solve(B,23,[(9,74)])
        X=take(B,Z,t) if t>=114 else Z.astype(np.uint16)
        del Z
        if t>=116:X=local_tests(B,23,X,[(9,73),(9,72),(8,56),(8,55),(7,39),(6,26)]).astype(np.uint16)
        if C is not None:
            Y=spread(C,G.astype(np.int64),B,23)
            X=np.column_stack((X,Y.astype(np.uint16)))
            del Y,G
        print('t',t,'Slater, TI, after lifts',len(B),d,X.shape,flush=True)
        C,G=B,X
        if t>=116:proof(t,*linear_pair(t,B,X))
if __name__=='__main__':run()
