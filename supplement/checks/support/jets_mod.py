"""Modular interpolation of the allowed centered ideal. See cluster.md."""
from itertools import combinations, product
from functools import cache
from math import comb
import numpy as np
import os,sys
sys.path.insert(0,os.path.join(os.path.dirname(__file__),'lib'))
from flint import nmod_mat
P=65521
def mat(a):
    return nmod_mat(a.astype(np.int64).tolist(),P) if len(a) and a.shape[1] else nmod_mat(*a.shape,P)
def arr(a):
    return np.array(a.tolist(),np.int64).reshape(a.nrows(),a.ncols())
def reduced(a):
    if not a.size:return np.empty((0,a.shape[1]),np.int64)
    m,rank=mat(a).rref()
    return arr(m)[:rank]
def null(a):
    if len(a)==0:return np.eye(a.shape[1],dtype=np.int64)
    m,r=mat(a).nullspace()
    return arr(m)[:,:r].T

@cache
def mons(k,d,lo=2):
    if d==0:return [()]
    return [(i,)+a for i in range(lo,min(k,d)+1) for a in mons(k,d-i,i)]
@cache
def idx(k,d):
    return {a:i for i,a in enumerate(mons(k,d))}

@cache
def shifts(k,j):
    return [(i,(-1)**(j-i)*(comb(k-1-i,j-i)-(k-1)*(comb(k-1-i,j-1-i) if j>i else 0))) for i in range(j+1) if i!=1 and i<=k-1]

@cache
def restrict(k,a):
    if not a:return {():1}
    ans={}
    for u,c in restrict(k,a[1:]).items():
        for i,b in shifts(k,a[0]):
            x=tuple(sorted(u+(i,))) if i else u
            ans[x]=(ans.get(x,0)+c*b)%P
    return ans

def evalmons(X,k,d):
    return np.array([mult([X[i] for i in m],X[0]) for m in mons(k,d)],np.int64)
def mult(nums,start):
    for y in nums:
        start=start*y%P
    return start
def vand(X):
    return mult([X[:,j]-X[:,i] for i,j in combinations(range(X.shape[1]),2)],np.ones(len(X),np.int64))
def elementary(X):
    E=[np.ones(len(X),np.int64)]
    for x in X.T:
        E.append(np.zeros(len(x),np.int64))
        for j in range(len(E)-1,0,-1):
            E[j]=(E[j]+x*E[j-1])%P
    return E

def falling_jets(X):
    """Mixed derivatives of Delta^2 divided by Delta on a batch of distinct points."""
    n,k=X.shape
    V=np.zeros((3**k,n),np.int64);V[0]=vand(X)
    assert np.all(V[0]!=0)
    pairs=list(combinations(range(k),2))
    for i,j in pairs:
        step=3**i;step2=3**j
        inv=np.array([pow(int(y),-1,P) for y in X[:,j]-X[:,i]],np.int64)
        inv2=inv*inv%P
        # descending total degree update of (1+(h_j-h_i)/(x_j-x_i))^2
        A=V.reshape((-1,3,3**(j-i-1),3,step,n))
        for b,a in product(range(2,-1,-1),repeat=2):
            if a==0 and b==0:continue
            def B(y,z):return A[:,y,:,z,:,:]
            v=B(b,a)
            if b>0:v+=2*inv*B(b-1,a)
            if a>0:v-=2*inv*B(b,a-1)
            if a==2:v+=inv2*B(b,0)
            if b==2:v+=inv2*B(0,a)
            if a>0 and b>0:v-=2*inv2*B(b-1,a-1)
            v%=P
    return V

class Gen:
    def __init__(self,k,dmax):
        self.k=k;self.n=0;self.dmax=dmax
        self.inv={};self.weights={}
    def ensure(self,d):
        k=self.k
        sz=len(mons(k,d))
        if sz>self.n:
            self.n=max(sz,round(sz*1.5),min(len(mons(k,self.dmax)),42))
            n=self.n
            rng=np.random.default_rng(10000*k+d)
            X=np.array([rng.choice(P,k,replace=False) for j in range(n)],np.int64)
            X=(X-X.sum(axis=1,keepdims=True)*pow(k,-1,P))%P
            self.X=X; self.E=elementary(X); self.jet=falling_jets(X)
            self.weights.clear()
        if d not in self.inv:
            E=evalmons(self.E,k,d)[:,:sz]
            self.inv[d]=arr(mat(E).inv())
    def factors(self,a,b,c):
        key=(a,b,c)
        if key in self.weights:return self.weights[key]
        k=self.k; data=[];E1=[];E2=[]
        for I in combinations(range(k),a):
            ys=[j for j in range(k) if j not in I]
            x=self.X[:,I]
            e1=np.array(elementary(x),np.int64)
            v1=vand(x)
            for J in combinations(ys,b):
                K=tuple(j for j in ys if j not in J)
                sgn=(-1)**sum(u>v for l,u in enumerate(I+J+K) for v in (I+J+K)[l+1:])
                j=sum(3**x for x in J)+2*sum(3**x for x in K)
                z=self.jet[j]*sgn*(2**c)%P
                vals=z*v1%P*vand(self.X[:,J])%P*vand(self.X[:,K])%P
                data.append(vals);E1.append(e1);E2.append(elementary(self.X[:,J]))
        r=(np.array(data),np.array(E1).transpose(1,0,2),np.array(E2).transpose(1,0,2))
        if sum(x.nbytes for x in r)<5000000:self.weights[key]=r
        return r
    def cols(self,d):
        k=self.k
        M=k*(k-1)//2
        occ=[]
        for a in range(k+1):
            for b in range(k-a+1):
                c=k-a-b
                cost=M+sum(t*(t-1)//2 for t in (a,b,c))-b-2*c
                if cost<=d:occ.append((d-cost,a,b,c))
        if not occ:return
        self.ensure(d)
        sz=len(mons(k,d))
        for e,a,b,c in sorted(occ):
            vals,A,B=self.factors(a,b,c)
            rows=[]
            for p in range(e+1):
                for U in mons(a,p,1):
                    for V in mons(b,e-p,1):
                        v=mult([A[i] for i in U]+[B[i] for i in V],vals).sum(axis=0)[:sz]%P
                        rows.append(v)
                        if len(rows)==20:
                            yield np.array(rows)@self.inv[d]%P
                            rows=[]
            if rows:yield np.array(rows)@self.inv[d]%P

