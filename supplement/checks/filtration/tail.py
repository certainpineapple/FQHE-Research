"""Top-edge check for the two-point quotient. e=4, S=2n-5."""
from capfield import *
def get(n,e):
    Y,X,data=allg(n,e)
    keep=[data.index(z) for z in [('f',0,n-1),(0,n,1),(1,n,1)]]
    X0=Y[keep]
    j0=2*n-e-1-n
    T=X0[:,np.array([j>j0 for H,j in X])]
    V=nullrows(matrix(T.T))
    if not len(V):return
    assert len(V)==1
    a=V[0]
    Z=a@X0
    y={X[i]:z for i,z in enumerate(Z) if z}
    print('n',n,'e',e,'combination',a,'nz',len(y),'jminmax',min(j for H,j in y),max(j for H,j in y),flush=True)
    return y
def Mraw(X,G,n):
    P=4*n-2
    def el(h,k):
        a,b=divmod(h,2);c,d=divmod(k,2)
        return ((-1 if b else 1) if d else int(b))*comb(n-a,c)
    def ev(H,j):
        a,b,c=H
        v=0
        for (Z,l),m in X.items():
            if l>P-j:continue
            x,y,z=Z
            t=el(a,x)*(el(b,y)*el(c,z)-el(b,z)*el(c,y))+el(a,y)*(el(b,z)*el(c,x)-el(b,x)*el(c,z))+el(a,z)*(el(b,x)*el(c,y)-el(b,y)*el(c,x))
            v+=t*comb(P-j,l)*m
        return v
    return [ev(H,a) for H,a in G]
def out(n=15,e=4):
    v=get(n,e)
    G=tabs(e-2)
    T=Mraw(v,G,n)
    print('G',[(G[i],z) for i,z in enumerate(T) if z][:5],flush=True)
    print('top',[(h,z) for h,z in v.items() if h[1]==n-e-1])
if __name__=='__main__':out(*map(int,sys.argv[1:]))

def torow(S,G,n,e):
    P=4*n-2
    U=[]
    for H,a in G:
        def el(h,k):
            d,b=divmod(h,2);i,m=divmod(k,2)
            return ((-1 if b else 1) if m else int(b))*fl(n-i,d)
        Z=[[el(h,k) for k in S] for h in H]
        U.append(det3(*Z)*fl(P-(2*n-e-1-shiftc(S)),a))
    return U
def gauge(e):
    T=[];G=tabs(e-2)
    for typ in (0,1):
        for i in range(e):
            z=[]
            for H,j in G:
                if sum(h%2 for h in H)!=typ+1:
                    z.append(0);continue
                hh=tuple(sorted(H,key=lambda t:t%2!=typ))
                a,b,c=(t//2 for t in hh)
                z.append(sg(hh)*(e-2+typ+2*i-3*(a+b-1+c)) if a<=i<b else 0)
            if any(z):T.append(z)
    return T
def status(n=14,e=4):
    P=4*n-2
    X,ix=cone(n,e,0)
    G=tabs(e-2)
    s=[prod(fl(n,h//2) for h in H)*fl(P,a) for H,a in G]
    Y,K,D=allg(n,e)
    S=[D.index(z) for z in [(0,n,1),(1,n,1)]]
    groups=[]
    for t in [0,1,2]:
        groups.append([torow(H,G,n,e) for H,j in X if j==t and (t<2 or 1 in H)])
    def row(v):
        m=Mraw({X[i]:int(z) for i,z in enumerate(v) if z},G,n)
        return [z*y for z,y in zip(m,s)]
    groups.extend([[row(Y[S[0]]-Y[S[1]]+(5*n-1)*(n-e+1)*Y[n-1])],[[a*b for a,b in zip(r,s)] for r in gauge(e)]])
    groups.extend([[row(Y[i]) for i in S],[row(u) for u in Y[2*n:]]])
    T=[]
    out=[]
    for Z in groups:
        T.extend(Z)
        out.append(fmpz_mat(T).rank())
    print('n',n,'e',e,'G',len(G),'ranks',out,flush=True)
    return groups

def dims(n,e=4,q=65521):
    Y,X,D=allg(n,e)
    ix={a:i for i,a in enumerate(X)}
    js=np.array([j for H,j in X])
    G=tabs(e-2)
    low=js<=1
    sm=np.array([j==2 and 1 in H for H,j in X])
    W=symm(n,e,[(tuple(invh(n,h) for h in H),4*n-2-j) for H,j in G],q).T
    ker=nullrows(matrix(W[low|sm],q),q)
    print('defect',ker.shape[0])
    Z=Y@W%q@ker.T%q
    print('angular defect',[D[i] for i in np.flatnonzero(Z.any(axis=1))][:20])
    piv=lambda x:nullrows(matrix((x%q).T,q),q)
    for top in [n-6,n-5,n-4,n-3,n-2,n-1,n,n+1,n+2,n+3,2*n-4]:
        M=Y[:,js>top]
        M=M[:,M.any(axis=0)]
        A=piv(np.column_stack((M,Z)))
        B=A@Y%q
        T=B[:,~(low|sm)]
        sel=np.flatnonzero(T.any(axis=1))
        if len(sel):
            print('top',top,'dim',len(sel),'support',[D[i] for i in np.flatnonzero(A[sel[0]])],flush=True)
        else:print('top',top,'dim 0')
if __name__=='__main__' and False:dims(12)

def yes(n,e=4,q=65521):
    Y,X,D=allg(n,e)
    js=np.array([j for H,j in X])
    W=np.vstack([globalrows(n,e,q),readrow(n,e,q)]).T
    low=(js<=1)|np.array([j==2 and 1 in H for H,j in X])
    B=W[low]
    C=Y@W%q
    r=lambda U:matrix(U%q,q).rank()
    def rank(R):
        U=np.vstack((B,R))
        return r(U[:,:-1]),r(U)
    print('num',n,e,'low',r(B[:,:-1]),r(B),'gauge',rank(C[:2*n]),'full',rank(C),flush=True)
    for top in range(n-6,2*n-e+1):
        M=Y[:,js>top];M=M[:,M.any(axis=0)]
        K=nullrows(matrix(M.T%q,q),q) if M.shape[1] else np.eye(len(M),dtype=np.int64)
        z=rank(K@C%q)
        print(top,z,end=' ',flush=True)
        if z[1]>z[0]:
            F=np.column_stack([np.vstack((B,K@C%q))])
            Nul=nullrows(matrix(F[:,:-1].T%q,q),q)
            i=next(u for u in Nul if int(u@F[:,-1])%q)
            S=i[len(B):]@K%q
            print('used',[D[j] for j in np.flatnonzero(S)][:16],flush=True)
            break
    print()
    return Y,X,D,W,B,C
