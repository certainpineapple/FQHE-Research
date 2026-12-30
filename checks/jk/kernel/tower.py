"""Single-threaded residue systems on a common finite set. All products in BLAS
are exact sums of integers < 2^53, with reductions between multiplications."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
import gc
from ward_full import *
from time import perf_counter
from itertools import combinations
from random import Random
from math import comb

clock=perf_counter()
U=16
TMAX={15:120,14:104,13:89,12:75,11:62,10:50,9:40,8:31,7:23,6:16,5:10,4:6,3:3,2:1,1:0}
def lo(k):return max(0,deg(k))
def cut(k,t):
    if k>=11:return t-TMAX[k-1]
    if k==10:return max(8,t-40)
    return (2*t-1)//k+1
# Only jets through h are requested from child terms u^h. External derivatives
# evaluated AFTER residue multiplication require no deeper child jets.
def get_depth():
    dep={}
    for k in range(1,15):
        q=max(t-cut(k+1,t) for t in range(lo(k+1)-2 if k>=9 else lo(k+1),TMAX[k+1]+1))
        for t in range(lo(k),TMAX[k]+1):dep[k,t]=max(0,q-t)
    return dep
def mod(x):
    if x.dtype==np.float64:assert not x.size or abs(x).max()<2.0**53
    return x.astype(np.int64)%P
def mm(A,B):
    assert A.shape[-1]*P**2<2**53 and A.shape[-1]==B.shape[-2]
    return mod(np.matmul(A.astype(np.float64,copy=False),B.astype(np.float64,copy=False)))
def mb(a,b,n):
    return [sum(x*y for x,y in zip(a[:i+1],b[i::-1]))%P for i in range(n)]
class NodeT:
    def __init__(self,k,t,L,m=None):
        self.k=k;self.t=t;self.m=cut(k,t) if m is None else m
        self.E=self.m-1
        self.c=2*t-1-k*self.E
        self.w=t-self.m-lo(k-1)+1 if k>1 else 1
        self.src=[]
        self.width=0
        for h in range(self.w) if k>1 else ():
            u=t-self.m-h
            F=L[k-1,u]
            if F.dim:
                self.src.append((h,F,self.width))
                self.width+=F.dim
        self.dim=0
        self.C=ZERO(self.width,0)
        if k<=9:self.setknown()
    def setknown(self):
        k=self.k;t=self.t;e=t-deg(k)
        N=leaf(k,0,e,False)
        self.dim=N.dim
        if not self.dim or k==1:return
        v=t-self.m-deg(k-1)
        V=fusedrow(k-1,v,0)
        W=[]
        for h,F,i in self.src:
            L=leaf(k-1,0,v-h,False)
            W.append(powerMean(k-1,v-h,h)@L.maps[0]%P)
        Q=op(k,e,self.m)@N.maps[0]%P
        self.C=inbasis(V@np.hstack(W)%P,V@Q%P)
        assert self.C.shape==(self.width,self.dim)
    def solve(self,rows,expect):
        Z=ker(rows)
        self.C=Z
        self.dim=Z.shape[1]
        assert self.dim>=expect
class Grid:
    def __init__(self,k,Z):
        self.k=k;n=len(Z)
        self.n=n
        ss=list(combinations(range(n),k))
        self.idx={sum(1<<x for x in S):i for i,S in enumerate(ss)}
        self.inside=ix=np.array(ss,dtype=np.int32)
        self.outside=np.array([[x for x in range(n) if x not in S] for S in ss],dtype=np.int32)
        self.size=len(ss)
        self.Z=Z
        self.X=np.array(Z,dtype=np.int64)[ix]
        self.J={}
        self.powers=np.ones((n,n,22),dtype=np.int64)
        for i,x in enumerate(Z):
            for j,y in enumerate(Z):
                b=0 if i==j else inv(x-y)
                for p in range(1,22):self.powers[i,j,p]=self.powers[i,j,p-1]*b%P
        self.delta=(np.array(Z)[:,None]-np.array(Z)[None,:])%P
    def connect(self,child):
        # Deleting node i yields a child with i as one external location.
        k=self.k
        R=np.array(list(self.idx),dtype=np.int32)
        self.sub=np.array([child.idx[w] for w in (R[:,None]^(1<<self.inside)).ravel().tolist()],dtype=np.int32).reshape((-1,k))
        self.ext=self.inside-np.arange(k,dtype=np.int32)[None,:]
        assert (child.outside[self.sub,self.ext]==self.inside).all()
    def root(self,dep):
        V=self.powers[self.inside,self.outside,1:dep+2]
        self.J[0]=V[:,:,:,None].astype(np.uint16)
    def basis(self,child,N,S):
        # principal parts Q[i,l] at every root i, before the subspace matrix N.C
        k=self.k;B=self.inside[S]
        b=len(B);r=N.w
        A=np.zeros((b,k,r,N.width),dtype=np.int64)
        if not N.width:return A.reshape((b,k*r,0))
        u=[self.powers[B[:,None,:],B[:,:,None],l+1].sum(axis=2)*inv(k-1)%P for l in range(r)]
        prod0=np.ones((b,k),dtype=np.int64)
        for l in range(k):
            v=self.delta[B[:,l,None],B]
            prod0=prod0*np.where(v==0,1,v)%P
        ones=np.ones((b,k),dtype=np.int64)
        for h,F,start in N.src:
            shift=N.E-F.E
            if shift<0:shift0=shift%(P-1)
            else:shift0=shift
            T=np.zeros((b,k,h+1,h+1),dtype=np.int64)
            q0=ones
            base=prod0
            while shift0:
                if shift0%2:q0=q0*base%P
                shift0//=2
                if shift0:base=base*base%P
            D=[q0]
            for a in range(1,h+1):
                z=sum(D[a-i]*u[i-1] for i in range(1,a+1))%P
                D.append(z*((-shift*(k-1)*inv(a))%P)%P)
            for l in range(h,-1,-1):
                coeff=fall(h,l)*inv(prod(range(N.m+1,N.m+l+1)))%P
                for j in range(l+1):
                    for v in range(l-j+1):
                        T[:,:,j,v]+=coeff*D[l-j-v]
                if l:D=mb(D,u,l)
            W=child.J[F.t][self.sub[S],self.ext[S],:h+1,:]
            A[:,:,:h+1,start:start+F.dim]=mm(T%P,W)
        return A.reshape(b,k*r,N.width)
    def moments(self,N,S,A,imin,imax):
        X=self.X[S];r=N.w
        M=np.zeros((len(X),imax-imin,self.k,r),dtype=np.int64)
        powX=np.ones_like(X)
        for d in range(imax):
            for j in range(r):
                if imin<=d+j<imax:
                    M[:,d+j-imin,:,j]=powX*(comb(d+j,j)%P)%P
            powX=powX*X%P
        return mm(M.reshape(len(X),imax-imin,-1),A)
    def evaluate(self,child,N,dep):
        k=self.k
        dim=N.dim
        if not dim:return
        a=dep+1;r=N.w;g=len(self.Z)-k
        J=np.empty((self.size,g,a,dim),dtype=np.uint16)
        n=max(1,min(256,2000000//(k*r*max(1,N.width))))
        for offset in range(0,self.size,n):
            S=slice(offset,offset+n)
            B=self.inside[S]
            Q=self.basis(child,N,S)
            T=mm(Q.reshape(-1,N.width),N.C).reshape(len(B),k*r,dim)
            L=np.empty((len(B),g,a,k,r),dtype=np.int64)
            for h in range(a):
                for j in range(r):
                    W=self.powers[B[:,None,:],self.outside[S][:,:,None],h+j+1]
                    L[:,:,h,:,j]=W*(((-1)**j*comb(j+h,h))%P)%P
            J[S]=mm(L.reshape(len(B),g*a,k*r),T).reshape(len(B),g,a,dim)
        self.J[N.t]=J
    def solve(self,child,N,expect,seed=193):
        if not N.width:return
        r=N.c
        assert r>=0
        ns=min(self.size, max(12, (N.width-expect+1)*2//max(1,r)+15))
        ids=Random(seed+N.t).sample(range(self.size),ns)
        W=self.basis(child,N,ids)
        V=self.moments(N,ids,W,0,r).reshape(ns*r,N.width)
        N.solve(V,expect)
        say('grid',self.k,N.t,'m,c',N.m,r,'src',N.width,'positions',ns,'left',N.dim,'Dhw',expect,'sec',round(perf_counter()-clock,1))
    def check(self,child,N):
        if not N.dim:return
        ids=[0,self.size-1]
        A=self.basis(child,N,ids)
        V=self.moments(N,ids,A,0,N.c+1)@N.C%P
        assert not V[:,:N.c].any()
        l=leaf(self.k,0,N.t-deg(self.k),False)
        for i,b in enumerate(ids):
            X=tuple(int(x) for x in self.X[b])
            s=(-1)**(self.k*N.E+N.t+1)
            u=fastrow(self.k,N.t-deg(self.k),X)@l.maps[0]%P
            assert not ((V[i,-1]-s*u)%P).any(),(self.k,N.t,i)
def tower(end=15,Z=None):
    if Z is None:Z=Random(171783).sample(range(10,P-10),U)
    L={}
    dep=get_depth()
    prev=None
    for k in range(1,end+1):
        G=Grid(k,Z)
        if k>1:G.connect(prev)
        if k==1:G.root(dep[1,0])
        for t in range(lo(k)-(2 if k>=10 else 0),TMAX[k]+1):
            if k>1 and (k*(t-lo(k-1))<2*t):continue
            N=NodeT(k,t,L)
            L[k,t]=N
            if k>=10:
                expect=hinv(k,0,t-deg(k),False)
                G.solve(prev,N,expect)
                if t<lo(k):assert not N.dim,(k,t,N.dim)
            elif k>1:G.check(prev,N)
            if k<end and t>=lo(k) and k>1:G.evaluate(prev,N,dep[k,t])
        say('level',k,'seconds',round(perf_counter()-clock,2),'MB',round(sum(x.nbytes for x in G.J.values())/1e6,2))
        prev=G
        gc.collect()
    return L
if __name__=='__main__':
    tower(int(sys.argv[1]) if len(sys.argv)>1 else 15)
