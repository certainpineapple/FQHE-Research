"""Restriction of the uniform contact solutions to a Lambda cutoff, D=0."""
from apoly import *
from opgen import gen_ext
def allg(n,e=4):
    X,ix=cone(n,e,0)
    S=2*n-e-1
    ga=np.zeros((len(X),2*n),np.int64)
    for z,(H,j) in enumerate(X):
        typ=sum(h%2 for h in H)-1
        if typ not in (0,1):continue
        t=tuple(sorted(H,key=lambda h:h%2!=typ))
        a,b,c=[h//2 for h in t]
        for j0 in range(a,b):
            ga[z,n*typ+j0]=sg(t)*(S+typ+2*j0-3*(a+b-1+c))
    def apply(H,j):
        def uvcoord(h):
            d,b=dec(h)
            return [(2*d,-1),(2*d+3,1)] if b else [(2*d,5*n-2-d),(2*d+3,d+1)]
        for x in product(*map(uvcoord,H)):
            t=tuple(h for h,v in x)
            if min(t)<0 or max(t)>2*n+1 or len(set(t))<3:continue
            yield ix[tuple(sorted(t)),j],sg(t)*prod(v for h,v in x)
    data=[('f',t,i) for t in (0,1) for i in range(n)]
    Y=list(ga.T)
    for t in (0,1):
        for i in range(-1,n+1):
            j=S-t-i
            for b in range(int(i<0 or i==n),2):
                v=np.zeros(len(X),np.int64)
                for (H,r),x in gen_ext(t,b,i,j).items():
                    for col,z in apply(H,r):v[col]+=z*x
                data.append((t,i,b))
                Y.append(v)
    return np.array(Y),X,data
def check(n=23,e=4,q=65521):
    Y,X,data=allg(n,e)
    js=np.array([j for H,j in X])
    def ker(cut):
        V=Y[:,js>cut]
        V=V[:,V.any(axis=0)]
        return nullrows(matrix(V.T%q,q),q)
    K=ker(2)
    print('total',len(data),'dependence',len(K))
    for t in range(8,0,-1):
        W=ker(n-t)
        W=W[((W@Y[:,js>2])%q).any(axis=1)]
        print('cut n -',t,'dim',len(W),'support',[(data[i],int(sum(W[:,i]!=0))) for i in np.flatnonzero(W.any(axis=0))],flush=True)
        if len(W):break
    return Y,X,data
if __name__=='__main__':check(*map(int,sys.argv[1:]))
