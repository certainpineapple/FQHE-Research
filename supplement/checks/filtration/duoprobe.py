"""Modular electronic amplitudes for two higher rows at arbitrary pairs plus singles.
All derivatives are finite jets. Jets t,s (high-row derivative) have orders l,h;
epsilons (broken or double-high pairs) each have order 1.
"""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
from twospin import *
from direct import chart, sign, low, wedgeidx, subsets
from functools import cached_property
class Ring:
    def __init__(self,q,r,p):
        self.q=q
        self.e=1<<r
        self.p=p
        self.dim=D=self.e*(p+1)**2
        s=[]
        for a in range(p+1):
            for b in range(p+1):
                for k in range(0,self.e):
                    s.append((a,b,k))
        self.s=s
        self.ix={a:i for i,a in enumerate(s)}
        self.one=np.zeros(D,np.int64)
        self.one[0]=1
        self.o=self.one[:self.e]
        self.idx=np.full((D,D),D,np.int64)
        self.ixy=[]
        for i,(a,b,u) in enumerate(s):
            for j,(c,d,v) in enumerate(s):
                if a+c>p or b+d>p or u&v:continue
                self.idx[self.ix[a+c,b+d,u|v],j]=i
                if (i|j)<self.e:self.ixy.append((i,j,u|v))
        self.jt=self.one.copy()*0;self.js=self.jt.copy()
        self.jt[self.ix[1,0,0]]=1;self.js[self.ix[0,1,0]]=1
    def point(self,x,eps=0):
        y=self.one*x
        if eps:y[1<<(abs(eps)-1)]=1 if eps>0 else self.q-1
        return y
    def times(self,X):
        return np.append(X,0)[self.idx]
    def mul(self,A,B):
        return self.times(A)@B%self.q
    def sq(self,A):
        return self.mul(A,A)
    def power(self,A,d):
        if d==0:return self.one
        if d==1:return A
        z=self.sq(self.power(A,d//2))
        return self.mul(z,A) if d%2 else z
    def inv(self,A):
        assert not A[self.e:].any()
        z=pow(int(A[0]),-1,self.q)
        X=(self.one-A*z)%self.q
        return (self.one+X+self.sq(X))*z%self.q
    def emat(self,A):
        # power-major array (epsilon,...) -> eps convolution
        R=np.full((self.e,self.e),self.e,np.int64)
        for i,j,k in self.ixy:R[k,j]=i
        return np.concatenate([A,0*A[:1]])[R]
    def exterior(self,rows,d):
        # rows: list of (eps,2,d) arrays of A terms and B terms
        E=self.o[:,None,None]
        q=self.q
        for r,C in enumerate(rows):
            ix,cols,sg=wedgeidx(d,r)
            R=np.zeros((self.e,2,E.shape[1],len(ix)),np.int64)
            # contraction of each exterior power with one more row
            for u,v,w in self.ixy:
                for h in range(2):
                    block=np.ascontiguousarray(E[u][:,ix])
                    B=C[v,h,cols]*sg
                    R[w,h]+=np.einsum('jik,ik->ji',block,B,optimize=False)
            E=R.reshape(self.e,-1,len(ix))%q
        return E
    def contract(self,M,E):
        q=self.q
        # M shape (2^b,dim), E shape (eps,2^b,D')
        R=np.zeros((self.dim//self.e,self.e,E.shape[-1]),np.float64)
        H=M.T.copy().reshape(-1,self.e,len(M)).astype(np.float64)
        E=E.astype(np.float64)
        for i,j,k in self.ixy:R[:,k]+=H[:,i]@E[j]
        assert (1<<53)>len(M)*self.e*q*q
        return (R.astype(np.int64)%q).reshape(self.dim,E.shape[-1])
@cache
def getring(q,r,p):return Ring(q,r,p)
@cache
def comp4(d):
    cols=subsets(d,d-4)
    idx=[];val=[]
    for C in cols:
        H=tuple(i for i in range(d) if i not in C)
        idx.append(H);val.append((-1)**sum(H))
    return np.array(idx),np.array(val)
def minor4(M,H,q):
    d=M.shape[1]
    J,sg=comp4(d)
    # exterior square of M
    a,b=np.array(subsets(len(M),2)).T
    c,e=np.array(subsets(d,2)).T
    U=(M[a[:,None],c]*M[b[:,None],e]-M[a[:,None],e]*M[b[:,None],c])%q
    def index(G,n,r,s):
        i,j=G[:,r],G[:,s]
        return n*i-i*(i+1)//2+(j-i-1)
    f=index(H,len(M),0,1)
    g=index(H,len(M),2,3)
    V=np.zeros((len(H),len(J)),np.int64)
    for i,j in combinations(range(4),2):
        a,b=[x for x in range(4) if x not in (i,j)]
        c=index(J,d,i,j);e=index(J,d,a,b)
        V+=(-1)**(i+j-1)*(U[f[:,None],c]*U[g[:,None],e])
    return V*sg%q

def lowjets(s,X,V,G,D):
    # D = eval ring. X has at most one epsilon.
    q=s.q
    A,B,Ap,Bp=low(s,X[0])@V%q
    T=np.zeros((D.e,2,V.shape[1]),np.int64)
    T[:,0]=(A[None]*D.o[:,None]+Ap[None]*(X[:D.e]-X[0]*D.o)[:,None])%q
    T[:,1]=(B[None]*D.o[:,None]+Bp[None]*(X[:D.e]-X[0]*D.o)[:,None])%q
    T[:,0]=(T[:,0]+D.emat(G[:D.e])@T[:,1])%q
    return T
@cache
def dcoeff(P,m,row):
    l,i=row
    return tuple(sum((-1)**(j-v)*comb(j,v)*weight2(P,m,row,v) for v in range(j+1)) for j in range(l+1))
def slot(s,D,T,E,row):
    # coefficient of t^j (Taylor normalization), use j-th finite difference on monomials
    l,i=row
    D0=np.zeros((D.p+1,D.e),np.int64)
    for y,c in enumerate(dcoeff(s.P,s.m,row)):
        d=i-l+y
        if not c:continue
        assert d>=0
        x=pow(T,d,s.q)*D.o
        if E and d:x[1<<(abs(E)-1)]=(1 if E>0 else -1)*d*pow(T,d-1,s.q)%s.q
        D0[y]=x*(c%s.q)%s.q
    return D0
def highjet(s,D,V,E):
    q=s.q
    i=V[0];j=V[1]
    keys=sorted({x for a in s.cmap for x in a})
    gy={k:m for m,k in enumerate(keys)}
    A=np.array([slot(s,D,i,E[0],a) for a in keys])
    B=np.array([slot(s,D,j,E[1],a) for a in keys])
    a,b=np.array([(gy[k],gy[l]) for k,l in s.cmap]).T
    Z=np.zeros((len(a),D.p+1,D.p+1,D.e),np.int64)
    for x,y,v in D.ixy:
        Z[:,:,:,D.e-1-v]+=A[a,:,x,None]*B[b,None,:,y]-A[b,:,x,None]*B[a,None,:,y]
    return Z.reshape(len(a),D.dim)%q

class Electronic:
    def __init__(self,s):
        self.s=s;self.q=s.q
        self.H=np.array(s.H,np.int64)
        self.p=max(max(y) for y in s.lh)
        self.key={occ:i for i,occ in enumerate(s.cmap)}
        self.last=np.array([pow(s.m+2,s.m+3-sum(s.orbs[i][0] for i in h),s.q) for h in s.H],np.int64)
    @lru_cache(maxsize=8)
    def setup(self,w):
        V,f=chart(self.s,w)
        H=minor4(V,self.H,self.q)
        return V,f,H
    def plain(self,W,Z,X,ep,Gamma,sgn):
        s=self.s;q=s.q
        D=getring(q,Gamma,self.p)
        V,det,H=self.setup(tuple(W))
        # T,S shifted by epsilons, add high derivative jets. Ordinary coordinates are distinct.
        Y=[D.point(x,e) for x,e in Z]
        T=D.point(X[0],ep[0])+D.jt;S=D.point(X[1],ep[1])+D.js
        C=D.sq(T-S)
        f=sgn*det*pow(4,len(W),q)%q
        for a,b in combinations(W,2):f=f*pow(a-b,8,q)%q
        C=C*f%q
        for v in Y+[T,S]:
            for y in W:C=D.mul(C,D.power(v-y*D.one,4))
        R=[];P=[];Dp=[];K={}
        for i,Yi in enumerate(Y):
            g=sum((4*D.inv(Yi-t*D.one) for t in W),0*D.one)
            for j,Yj in enumerate(Y):
                if i==j:continue
                r=D.inv(Yi-Yj)
                g+=2*r
                if j>i:
                    C=D.mul(C,D.sq(Yi-Yj))
                    K[i,j]=(2*D.sq(r))%q
            R.append(lowjets(s,Yi,V,g%q,D))
            XY=D.mul(Yi-T,Yi-S)
            P.append(D.sq(XY))
            Dp.append(D.mul(2*XY,(2*Yi-T-S)%q))
        # Wick matching over the ordinary first derivatives.
        b=len(R)
        U=np.empty((1<<b,D.dim),np.int64);U[0]=D.one
        A=U.copy();A[0]=C
        for key,v in K.items():
            i,j=key
            K[key]=D.times(D.mul(v,D.mul(P[i],P[j])))
        L=[D.times(a) for a in P];Lp=[D.times(a) for a in Dp]
        for mask in range(1,1<<b):
            i=(mask&-mask).bit_length()-1
            rest=mask^(1<<i)
            A[mask]=L[i]@A[rest]%q
            Y0=Lp[i]@U[rest]
            for j in range(i+1,b):
                if (rest>>j)&1:Y0+=K[i,j]@U[rest^(1<<j)]
            U[mask]=Y0%q
        M=np.array([D.mul(x,y) for x,y in zip(A[::-1],U)])
        E=D.exterior(R,V.shape[1])
        R0=D.contract(M,E)
        Z=highjet(s,D,X,ep)
        K0=(Z@R0)%q
        assert (1<<53)>K0.shape[1]*q*q
        return (K0.astype(np.float64)@H.T.astype(np.float64)).astype(np.int64)%q
    def eval(self,w,x,debug=False,ret=False):
        s=self.s;q=s.q;t=monotonic()
        k=len(w);X=list(map(int,w))+list(map(int,x))
        assert 2*k+len(x)==s.N and len(set(X))==len(X)
        Y=np.zeros((len(s.cmap),len(s.H)),np.int64)
        for i,j in combinations(range(len(X)),2):
            # chosen higher slots are the first entry of each pair, or a free singleton;
            # coefficient at that pair is d_ordinary - d_high.
            W=tuple(z for l,z in enumerate(w) if l not in (i,j))
            a=int(i<k);b=int(j<k)
            Z=[(X[l],u+1) for u,l in enumerate((i,j)) if l<k]
            Z.extend((v,0) for l,v in enumerate(x,k) if l not in (i,j))
            ii=2*i if a else i+k
            jj=2*j if b else j+k
            sg0=(-1)**(ii+jj-1)
            Y+=self.plain(W,Z,[X[i],X[j]],[-a,-2*b],a+b,sg0)
        for i,v in enumerate(w):
            Y+=self.plain(w[:i]+w[i+1:],[(z,0) for z in x],[v,v],[0,1],1,1)
        Y=Y%q*self.last%q
        if ret:return Y
        out=np.zeros(s.size,np.int64)
        for lab,B in s.pairs.items():
            v=np.zeros(len(s.H),np.int64)
            for occ,c in B.items():
                d=sum(i-l for l,i in occ)
                ids=s.rr[d]
                v[ids]+=Y[self.key[occ],ids]*c
            out[s.track[lab]]=s.chain[lab]@(v%q)%q
        if debug:print('probe',len(x),'nonzero',np.count_nonzero(out),'time',round(monotonic()-t,3),flush=True)
        return out
def check(n,L,b,q=65521):
    s=Duo(n,L,q)
    k=n-b//2
    w=list(range(1,k+1));x=list(range(k+1,k+b+1))
    f=Electronic(s)
    u=f.eval(w,x,True)
    for a,d in [(7,1),(0,3)]:
        r=f.eval([j*d+a for j in w],[j*d+a for j in x],True)
        assert not ((r-u*pow(d,n*s.F-L-k,q))%q).any()
    print('checked translation and degree',n,L,b,flush=True)
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    if args:check(*args)
    else:
        for z in [(4,0,2),(5,1,4),(6,0,6),(7,1,4)]:check(*z)
