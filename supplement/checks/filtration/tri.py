"""One-high-CF triple test, paired spectators. Prime-field exploration.
Select [x^0 y^1 z^2] in an alternating highest weight wavefunction.
Of 2n-3 spectators, n-2 pairs and one singleton at 1.
The polynomial W whose roots are the pairs is sampled through its coefficients.
"""
from spin import *
from itertools import permutations
p=65521
def prodT(P,Q,q=p):
    R=np.zeros((P.shape[0],P.shape[1]+Q.shape[1]-1)+np.broadcast_shapes(P.shape[2:],Q.shape[2:]),np.int64)
    for j in range(P.shape[1]):
        R[:,j:j+Q.shape[1]]+=P[:,j,None]*Q
    return R%q
def der(P):
    return P[:,1:]*np.arange(1,P.shape[1])[None,:]
def inv(V,q=p):
    return np.array([pow(int(x),-1,q) if x%q else 0 for x in V],np.int64)

@cache
def perms(n):
    return [(t,(-1)**sum(i>j for i,j in combinations(t,2))) for t in permutations(range(n))]

@cache
def minors(d):
    A=list(combinations(range(d),3))
    return np.array(A).T,np.array([tuple(j for j in range(d) if j not in a) for a in A]).T,\
                 np.array([(-1)**(sum(a)-3) for a in A],np.int64)

def hodge(H,v,q,restrict=None):
    """H shape (samples, ordinary orbitals, kernel dim). v shape (ntriples,3).
    Det of columns of hole functionals on the kernel, the Hodge sign included."""
    n,w,d=H.shape
    (a,b,c),J,sign=minors(d)
    i,j,k=v.T
    if restrict is not None:i,j,k=i[restrict],j[restrict],k[restrict]
    size=len(i)
    res=np.empty((n,size,len(a)),np.int64)
    for s,(x,y,z) in enumerate(zip(a,b,c)):
        C=(H[:,:,x,None]*H[:,None,:,y]-H[:,:,y,None]*H[:,None,:,x])%q
        res[:,:,s]=sign[s]*(C[:,i,j]*H[:,k,z]+C[:,j,k]*H[:,i,z]+C[:,k,i]*H[:,j,z])
    return res%q

def wedge3(A,B,C,d=6,q=p):
    """Vectors (samples,t_power,kernel vector) -> 3-form on complementary triples."""
    J=minors(d)[1]
    i,j,k=J
    D=prodT(A[:,:,i],B[:,:,j],q)-prodT(A[:,:,j],B[:,:,i],q)
    D%=q
    order=np.array(list(combinations(range(d),3)))
    lookup={tuple(s):n for n,s in enumerate(J.T)}
    dic={tuple(sorted(s)):n for n,s in enumerate(J[:2].T)}
    # independent pairs are needed because complementary triples have three different pairs.
    pairs=np.array(list(combinations(range(d),2)))
    l,r=pairs.T
    D=(prodT(A[:,:,l],B[:,:,r],q)-prodT(A[:,:,r],B[:,:,l],q))%q
    ix={tuple(a):n for n,a in enumerate(pairs)}
    def get(i,j):return D[:,:,[ix[(a,b)] for a,b in zip(i,j)]]
    return (prodT(get(i,j),C[:,:,k],q)-prodT(get(i,k),C[:,:,j],q)+prodT(get(j,k),C[:,:,i],q))%q

def coeffs(s,W):
    q=s.q;K=(s.m+2)-(W.shape[1]-1);d=2*K;w=s.m+2
    # conversion from f,g paired basis to pure orbitals e_j,U_j
    half=pow(2,-1,q)
    kappa=(s.P-half*w)%q
    H=np.zeros((len(W),2*w,d),np.int64)
    for j in range(K):
        H[:,w-1+j+1:w-1+j+1+W.shape[1],j]=-W
        H[:,w-1+j:w-1+j+W.shape[1],K+j]=W
        if j<w-1:H[:,j:min(j+W.shape[1],w-1),j]=kappa*W[:,:min(W.shape[1],w-1-j)]
    H[:,:w-1]+=((s.P*pow(w,-1,q)-half)%q)*np.arange(1,w)[None,:,None]*H[:,w:2*w-1]
    return H%q

def triple(s,W):
    q=s.q;ns=len(W)
    gamma=7*pow(2,-1,q)%q
    beta=pow(2,-1,q)
    kappa=(s.P-beta*(s.m+2))%q
    w4=prodT(W,W,q)
    w4=prodT(w4,w4,q)
    w5=prodT(w4,W,q)
    dw=prodT(w4,der(W),q)
    # z=1 is the unpaired spectator. Drop the common factor W(1)^5.
    assert np.all(W.sum(axis=1)%q)
    r=(der(W).sum(axis=1)*inv(W.sum(axis=1)%q,q))%q
    def Z(P,d):
        if d<0 or d>=P.shape[1]:return np.zeros(ns,np.int64)
        return P[:,d]
    A=np.zeros((ns,3,6),np.int64)
    B=np.zeros((ns,3,6),np.int64)
    Ar=np.zeros((ns,6),np.int64)
    Br=np.zeros((ns,6),np.int64)
    for j in range(6):
        isf=j<3
        a=j%3
        u=a+int(isf)
        sg=-1 if isf else 1
        for h in range(3):
            B[:,h,j]=sg*Z(w5,h-u)
            A[:,h,j]=int(isf)*kappa*Z(w5,h-a)-sg*beta*u*Z(w5,h-u+1)+sg*gamma*Z(dw,h-u)
        Br[:,j]=sg
        Ar[:,j]=int(isf)*kappa-sg*beta*u+sg*gamma*r
    A%=q;B%=q;Ar%=q;Br%=q
    # r derivative either on (t-r)^2 or on (r-y)^2 or (r-z)^2 or on the pair and global factors.
    cr=(Ar[:,None,:]*np.array([1,-2,1])[None,:,None]+Br[:,None,:]*np.array([2,-2,0])[None,:,None])%q
    br=(Br[:,None,:]*np.array([2,-4,2])[None,:,None])%q
    @cache
    def col(h,u,v):
        # coefficient z^h of D'_z z^u (t-z)^2 (1-z)^v
        T=np.zeros((ns,3,6),np.int64)
        for i,c in enumerate([1,-2,1]):
            for b in range(v+1):
                e=u+2-i+b
                if e>h+1:continue
                T[:,i]+=(-1)**b*comb(v,b)*c*((A[:,h-e] if h>=e else 0)+(e*B[:,h-e+1] if e else 0))
        return T%q
    pieces=[]
    for i,j in [(1,2),(0,2),(0,1)]:
        R=0
        for a,c in enumerate([1,-2,1]):
            for u,v,C in [(2,2,cr),(1,2,br),(2,1,br)]:
                R=R+c*wedge3(col(i,a,u),col(j,2-a,v),C,6,q)
        pieces.append(prodT(w4[:,:,None],R%q,q))
    pieces[1]=(-pieces[1])%q
    return pieces

class Probe:
    def __init__(self,s):
        self.s=s
        self.n=s.n;self.q=s.q
        self.V=np.array(s.H)
        self.weights=s.high(lambda d: [x-d for x in range(3)])
    def __call__(self,W):
        s=self.s;q=s.q
        R=triple(s,W)
        H=coeffs(s,W)
        D=hodge(H,self.V,q)
        out=np.zeros((len(W),s.size),np.int64)
        for d,(ids,pos,C) in s.blocks.items():
            for x in range(3):
                t=x-d
                if t<0 or t>s.P:continue
                prod=(D[:,ids,:]@R[x][:,t,:,None])[:,:,0]%q
                out[:,pos]+=((prod@C.T)%q)*self.weights[d][:,x]
        return out%q
    def samples(self,count,seed=123):
        s=self.s;q=s.q
        rng=np.random.default_rng(seed)
        X=[]
        st=max(4,min(64,1800000//(20*len(s.H))))
        for j in range(0,count,st):
            ns=min(st,count-j)
            W=rng.integers(0,q,(ns,s.n-1),dtype=np.int64)
            W[:,-1]=1
            W[W.sum(axis=1)%q==0,0]+=1
            X.append(self(W))
        return np.vstack(X)

def test(n,L):
    import time
    t=time.time()
    s=Spin(n,L,p)
    f=Probe(s)
    A=f.samples(s.size+5)
    mat=matrix(A,p)
    r=mat.rank()
    ks=[(l,sum(1 for e in s.joints if e<=l)) for l in (2,3,4,5,n+L)]
    print('n L',n,L,'size',s.size,'paired triple rank',r,'kernel',s.size-r,'by cutoff',
           [(l,u-matrix(A[:,:u],p).rank()) for l,u in ks],'s',round(time.time()-t,2),flush=True)
if __name__=='__main__':
    for n in range(4,9):
        for L in range(0,max(n-4,2)+1):
            test(n,L)
