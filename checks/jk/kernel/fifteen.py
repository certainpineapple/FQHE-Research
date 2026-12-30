from tower import *
class ReadRange(Exception):pass
def addrr(Q,key,U):
    if key in Q:Q[key]=(Q[key]+U)%P
    else:Q[key]=U%P
@cache
def pathRead(N,B,h=0):
    # output is a dictionary indexed by child invariant degree t.
    # The multiply-by-mean power equals total remaining degree minus t.
    if not B:return {N.t:np.eye(N.dim,dtype=np.int64)}
    k=N.k
    r=B[0]
    Q={}
    for j in range(h+1):
        x=r-j-N.m
        if x<0:raise ReadRange(k,N.t,B,h,j,N.m)
        for a,F,i in N.src:
            if x>a:continue
            mult=comb(h,j)*pow(k-1,h-j,P)*pow(k,-h,P)%P
            mult=mult*(-1)**x*fall(a,x)*inv(prod(range(N.m+1,N.m+x+1)))%P
            V=pathRead(F,B[1:],h-j+a-x)
            for t,X in V.items():
                addrr(Q,t,mult*(X@N.C[i:i+F.dim]%P)%P)
    return Q
def groupRead(L,N,p):
    k=N.k;t=N.t
    A=t-lo(k-1);AB=t-lo(k-2)
    Q={}
    for a in range((p+2)//3,A+1):
        for b in range((p-a+1)//2,min(a,AB-a)+1):
            c=p-a-b
            if c<0:continue
            w=1 if a==c else 3 if a==b or b==c else 6
            for v,X in pathRead(N,(a,b,c)).items():
                addrr(Q,v,w*X)
    return {v:Q.get(v,ZERO(L[k-3,v].dim,N.dim)) for v in range(lo(k-3),t-p+1)}
def concat(X):return np.vstack(X)%P
def rkM(X):return X.shape[1]-ker(X).shape[1]
