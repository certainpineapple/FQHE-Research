"""Evaluation of the projected single-exciton highest weights with all but two electrons paired.
The ordered pairs are followed by the two remaining coordinates. See derivation in notes.
All calculations in this exploratory script are over a prime field.
"""
from tri import *
from math import prod
def powers(a,n,q):
    a=np.asarray(a,dtype=np.int64)
    R=np.empty(a.shape+(n+1,),dtype=np.int64)
    R[...,0]=1
    for j in range(n):R[...,j+1]=(R[...,j]*a)%q
    return R
def polynomial(roots,q):
    W=np.ones((len(roots),1),np.int64)
    for r in roots.T:
        V=np.zeros((len(roots),W.shape[1]+1),np.int64)
        V[:,1:]=W
        V[:,:-1]-=W*r[:,None]
        W=V%q
    return W
def prodcols(array,q):
    out=np.ones(len(array),np.int64)
    for a in array.T:out=out*a%q
    return out
def powvec(a,k,q):
    v=np.ones_like(a)
    while k:
        if k%2:v=v*a%q
        a=a*a%q
        k//=2
    return v
def coldata(s,W,z,K):
    q=s.q
    beta=pow(2,-1,q)
    gamma=7*beta%q
    kappa=(s.P-beta*(s.m+2))%q
    # f,g; b=g-z f
    g=powers(z,K,q)
    f=np.hstack((g[:,:K],0*g[:,:K]))
    b=np.hstack((-g[:,1:K+1],g[:,:K]))%q
    bd=np.hstack((-g[:,:K]*np.arange(1,K+1),0*g[:,:1],g[:,:K-1]*np.arange(1,K)))%q
    f1=np.hstack((0*g[:,:1],g[:,:K-1]*np.arange(1,K),0*g[:,:K]))%q
    bdd=np.hstack((0*g[:,:1],-g[:,:K-1]*np.arange(1,K)*np.arange(2,K+1),0*g[:,:2],g[:,:K-2]*np.arange(1,K-1)*np.arange(2,K)))%q
    pw=powers(z,W.shape[1]-1,q)
    Y=(pw*W).sum(axis=1)%q
    dv=(pw[:,:-1]*der(W)).sum(axis=1)%q
    ddv=(pw[:,:-2]*der(der(W))).sum(axis=1)%q
    Yi=inv(Y,q)
    R=dv*Yi%q
    R1=(ddv*Yi-R*R)%q
    A=(kappa*f-beta*bd+gamma*(R[:,None]*b%q))%q
    A1=(kappa*f1-beta*bdd+gamma*((R1[:,None]*b+R[:,None]*bd)%q))%q
    return Y,R,A,b,A1,bd

def ocol(z,A,B,q):
    # (t-z)^2 (A+2B/(z-t))
    return np.stack([(z*z%q)[:,None]*A+2*z[:,None]*B,-2*z[:,None]*A-2*B,A],axis=1)%q
def bcol(z,B,q):
    return np.stack([(z*z%q)[:,None]*B,-2*z[:,None]*B,B],axis=1)%q
def dcol(z,A,B,A1,B1,q):
    return (ocol(z,A1,B1,q)+np.stack([2*z[:,None]*A+2*B,-2*A,0*A],axis=1))%q
def dbcol(z,B,B1,q):
    return (bcol(z,B1,q)+np.stack([2*z[:,None]*B,-2*B,0*B],axis=1))%q

def ordinary1(s,W,z):
    q=s.q
    Y,R,A,b,_,_=coldata(s,W,z,2)
    T=ocol(z,A,b,q)[:,:,::-1]
    V=prodT(W,W,q);V=prodT(V,V,q)
    return prodT(V[:,:,None],T,q),powvec(Y,5,q)

def wedge(A,B,C,q):
    J=minors(6)[1]
    i,j,k=J
    pairs=np.array(list(combinations(range(6),2)))
    l,r=pairs.T
    D=(prodT(A[:,:,l],B[:,:,r],q)-prodT(A[:,:,r],B[:,:,l],q))%q
    ix={tuple(a):n for n,a in enumerate(pairs)}
    def get(i,j):return D[:,:,[ix[(a,b)] for a,b in zip(i,j)]]
    return (prodT(get(i,j),C[:,:,k],q)-prodT(get(i,k),C[:,:,j],q)+prodT(get(j,k),C[:,:,i],q))%q

def ordinary3(s,W,r,x,y):
    q=s.q
    z=[r,x,y]
    v=[coldata(s,W,t,3) for t in z]
    L={(i,j):inv(z[i]-z[j],q) for i in range(3) for j in range(3) if i!=j}
    C=[];B=[];dC=[];dB=[]
    fac=np.ones(len(W),np.int64)
    for i,(Y,R,A,b,A1,b1) in enumerate(v):
        fac=fac*powvec(Y,5,q)%q
        u=(2*sum(L[i,j] for j in range(3) if j!=i))%q
        if i==0:
            u1=(-2*sum(L[i,j]**2 for j in range(1,3)))%q
            shift=(u+5*R)%q
        else:
            u1=2*L[i,0]**2%q
        A=(A+u[:,None]*b)%q
        A1=((A1+u[:,None]*b1 if i==0 else 0)+u1[:,None]*b)%q
        C.append(ocol(z[i],A,b,q))
        B.append(bcol(z[i],b,q))
        dC.append(dcol(z[i],A,b,A1,b1,q) if i==0 else bcol(z[i],A1,q))
        dB.append(dbcol(z[i],b,b1,q) if i==0 else None)
    T=wedge(*C,q);dT=0
    for i in range(3):
        dT=dT+wedge(*(C[:i]+[dC[i]]+C[i+1:]),q)
    for i,j in combinations(range(3),2):
        fac=fac*((z[i]-z[j])**2%q)%q
        u=2*L[i,j]**2%q
        a=C.copy();a[i]=B[i];a[j]=B[j]
        d=dC.copy();d[i]=dB[i];d[j]=dB[j]
        R=wedge(*a,q)*u[:,None,None]%q
        T+=R
        if i==0:
            dT=dT-2*L[i,j][:,None,None]*R
        for k in range(3):
            if d[k] is not None:
                dT=dT+wedge(*(a[:k]+[d[k]]+a[k+1:]),q)*u[:,None,None]
    dT=(dT+shift[:,None,None]*T)%q
    V=prodT(W,W,q);V=prodT(V,V,q)
    return prodT(V[:,:,None],T%q,q),prodT(V[:,:,None],dT,q),fac

class Pair:
    def __init__(self,s):
        self.s=s;self.q=s.q
        self.V=np.array(s.H)
        self.weights=s.high(lambda d:range(s.P+1))
        self.lm={}
        self.block={}
        for d,(ids,pos,C) in s.blocks.items():
            l=np.array([s.joints[i] for i in pos])
            unique,u=np.unique(l,return_index=True)
            self.block[d]=(unique,[(int(a),int(b)) for a,b in zip(u,list(u[1:])+[len(l)])],self.weights[d][u])
        self.mind=min(s.blocks)
    def act(self,D,T,z,dT=None):
        s=self.s;q=s.q
        out=np.zeros((len(T),s.size),np.int64)
        pows=powers(z,s.F,q)
        zi=inv(z,q)
        for d,(ids,pos,C) in s.blocks.items():
            unique,splits,weights=self.block[d]
            j0=max(0,-d);j1=min(s.P,s.F-d)+1
            if j1<=j0:continue
            y=pows[:,j0+d:j1+d]
            V=T[:,j0:j1]
            if dT is not None:
                V=(dT[:,j0:j1]-V*(zi[:,None]*np.arange(j0+d,j1+d)%q)[:,:,None])%q
            Q=(y[:,:,None]*V)%q
            J=(weights[:,j0:j1]@Q)%q
            # sample x level x hole
            dot=(J@D[:,ids,:].transpose(0,2,1))%q
            for a,(u,v) in enumerate(splits):
                out[:,pos[u:v]]+=dot[:,a]@C[u:v].T%q
        return out%q
    def calc(self,roots,x,y):
        s=self.s;q=s.q
        W=polynomial(roots,q)
        D=hodge(coeffs(s,W),self.V,q)
        T,f=ordinary1(s,W,y)
        out=(self.act(D,T,x)*f[:,None])%q
        T,f=ordinary1(s,W,x)
        out=(out-self.act(D,T,y)*f[:,None])%q
        k=roots.shape[1]
        # C_{k-1}/C_k. sign changes by (m+2)-k = 2 (even).
        kk=(s.P-(s.m+2)*pow(2,-1,q))%q
        ratio=pow(int(4*kk),-1,q)
        for j,r in enumerate(roots.T):
            rest=np.delete(roots,j,axis=1)
            V=polynomial(rest,q)
            H=hodge(coeffs(s,V),self.V,q)
            T,dT,fac=ordinary3(s,V,r,x,y)
            delta=prodcols(r[:,None]-rest,q)
            fac=fac*powvec(inv(delta,q),10,q)%q*ratio%q
            out+=self.act(H,T,r,dT)*fac[:,None]
        return out%q
    def data(self,count,seed=432,cases=None):
        s=self.s;q=s.q
        rng=np.random.default_rng(seed)
        X=[];Z=[]
        st=max(8,min(64,2600000//(20*len(s.H))))
        for j in range(0,count,st):
            ns=min(st,count-j)
            if cases is None:
                w=np.array([rng.choice(q-1,s.n+1,replace=False)+1 for _ in range(ns)],np.int64)
            else:w=cases[j:j+st]
            X.append(self.calc(w[:,:-2],w[:,-2],w[:,-1]))
            Z.append(w)
        return np.vstack(X),np.vstack(Z)
def testpair(n,L):
    import time
    t=time.time()
    s=Spin(n,L,p)
    f=Pair(s)
    A,w=f.data(s.size+9)
    B=Probe(s).samples(s.size+9)
    mat=matrix(A,p)
    r=mat.rank()
    print('n L',n,L,'size',s.size,'pair probe rank',r,'triple',matrix(B,p).rank(),'joined',matrix(np.vstack([A,B]),p).rank(),'s',round(time.time()-t,2),flush=True)
    return A,w
if __name__=='__main__':
    for n,L in [(4,0),(4,1),(4,2),(5,0),(5,1),(5,2),(6,0),(6,1),(6,2),(7,3),(8,4)]:
        testpair(n,L)
