"""Hermite upper certificates from proper subgroups of JK. One thread.
All row reductions are modulo P and used for upper bounds on solution dimensions.
See the local support and counting proofs in Paper XII for why elimination over the prime is valid here."""
from bounds import *
import numpy as np
from time import perf_counter
from functools import lru_cache
import math
ZERO=lambda m,n: np.zeros((m,n),dtype='int64')
def say(*a):print(*a,flush=True)
def arr(M):return np.array(M.tolist(),dtype='int64').reshape((M.nrows(),M.ncols()))
def ker(M):
    if not len(M):return np.eye(M.shape[1],dtype='int64')
    V,d=nmod_mat((M%P).tolist(),P).nullspace()
    return arr(V)[:,:d].copy()
def binomial(n,i):
    return comb(n,i) if n>=0 else (-1)**i*comb(-n+i-1,i)
def inv(x):return pow(int(x),-1,P)
def muls(a,b,z):
    return [sum(x*y for x,y in zip(a[:i+1],b[i::-1]))%P for i in range(z)]
def sprod(V,z):
    v=[1]+[0]*(z-1)
    for x,n in V:
        if n:v=muls(v,[binomial(n,i)*pow(x,i,P)%P for i in range(z)],z)
    return v
def points(k,j,i):
    return tuple(Random(5029*i+8731).sample(range(1,P),k+j))
def rankD(k,j,e,g):
    l=k+3*j
    with redirect_stdout(StringIO()):
        return len(fp(l,e,j))-(len(fp(l,e,j+1)) if g and k>=3 else 0)
def hinv(k,j,e,g):return rankD(k,j,e,g)-rankD(k,j,e-1,g)
@cache
def raiseJK(l,e,M):
    C=inputs(l,e)
    R=inputs(l,e+1)
    idx={T:i for i,T in enumerate(R)}
    B=ZERO(len(R),len(C))
    for i,T in enumerate(C):
        for b,(h,r) in enumerate(T):
            for t,c in [(r,h+l-1-r-M),(r-1,l-r)]:
                if t<0 or not c or (h+1,t) in T:continue
                U=T[:b]+((h+1,t),)+T[b+1:]
                B[idx[tuple(sorted(U))],i]+=sign(U)*c
    return B
@cache
def minorPlan(l,e):
    T=inputs(l,e)
    if not T:return []
    U=sorted(set().union(*T))
    idx={u:i for i,u in enumerate(U)}
    p=tuple(idx[u] for u in T[0]);w=tuple(i for i in range(len(U)) if i not in p)
    plan=defaultdict(list)
    for i,S in enumerate(T):
        a=tuple(j for j,u in enumerate(T[0]) if u not in S)
        b=tuple(w.index(idx[u]) for u in S if u not in T[0])
        L=list(p)
        for x,y in zip(a,b):L[x]=w[y]
        plan[len(a)].append((i,sign(L),a,b))
    groups=[]
    for r,G in sorted(plan.items()):
        i,sg,a,b=zip(*G)
        groups.append((r,np.array(i),np.array(sg),np.asarray(a,dtype='int64'),np.asarray(b,dtype='int64')))
    return U,p,w,groups
@lru_cache(maxsize=10000)
def fastrow(l,e,Z):
    U,p,w,G=minorPlan(l,e)
    f=roots2coeff(Z)
    R=vectors(f,U)
    B=nmod_mat([R[U[i]] for i in p],P)
    s=int(B.det())
    if not s:
        if nmod_mat(list(R.values()),P).rank()<l:return ZERO(1,len(inputs(l,e)))[0]
        return np.array(row(l,e,f),dtype='int64')
    if not w:return np.array([s],dtype='int64')
    D=arr(nmod_mat([R[U[i]] for i in w],P)*B.inv())
    V=ZERO(1,len(inputs(l,e)))[0]
    for r,I,sg,A,C in G:
        if r==0:V[I]=s;continue
        if r==1:d=D[C[:,0],A[:,0]]
        elif r==2:
            d=D[C[:,0],A[:,0]]*D[C[:,1],A[:,1]]-D[C[:,0],A[:,1]]*D[C[:,1],A[:,0]]
        else:
            d=0
            for b in permutations(range(r)):
                v=1
                for h,i in enumerate(b):v=v*D[C[:,i],A[:,h]]%P
                d=d+sign(b)*v
        V[I]=sg*s*(d%P)%P
    return V
def fullpoints(Z,k):return Z[:k]+Z[k:]*3
class Node:
    @lru_cache(maxsize=24000)
    def canon(self,Z,r):
        return self.jets(Z,r)
    def value(self,Z,r):
        # Invariant homogeneous functions and their weighted jets.
        a=Z[0];b=(Z[1]-a)%P;z=inv(b)
        U=tuple((x-a)*z%P for x in Z)
        V=self.canon(U,r)
        if r==1:return V*pow(b,self.t,P)%P
        h=self.k*self.ex+self.j*self.ey-2*self.t
        return np.array([[binomial(h-i,n-i)*pow(b,self.t+i,P)*pow(-a,n-i,P)%P if i<=n else 0 for i in range(r)] for n in range(r)],dtype='int64')@V%P
class Leaf(Node):
    def __init__(self,k,j,e,g):
        self.k=k;self.j=j;self.e=e;self.l=l=k+3*j;self.t=deg(l)+e
        self.ex=self.ey=0
        self.dim=hinv(k,j,e,g)
        if not self.dim:return
        with redirect_stdout(StringIO()):
            V=fp(l,e,j)
            W=rows(l,e,j,'D')+(fp(l,e,j+1) if g and k>=3 else [])
        # Independent coordinates in E_j, then apply the HW and gate rows.
        A,d=nmod_mat(fmpz_mat(V),P).rref()
        assert d==len(V)
        piv=[next(i for i,x in enumerate(v) if x) for v in A.tolist()]
        M=np.eye(len(inputs(l,e)),dtype='int64')[:,piv]
        if W:
            M=M@ker(arr(nmod_mat(fmpz_mat(W),P))[:,piv])%P
        assert M.shape[1]==self.dim
        self.maps=[M]
    def jets(self,Z,r):
        l=self.l;e=self.e;Z=fullpoints(Z,self.k)
        while len(self.maps)<r:
            i=len(self.maps)
            self.maps.append((raiseJK(l,e+i-1,0)@self.maps[-1]%P)*inv(i)%P)
        return np.stack([fastrow(l,e+h,Z)@self.maps[h]%P for h in range(r)])
@cache
def leaf(k,j,e,g):
    return Leaf(k,j,e,g)
class Void:
    dim=0
empty=Void()
class Parent(Node):
    def __init__(self,k,j,e,g,ax,ay,wx,wy,fetch,num=60,goal=None,name='',progress=True):
        self.k=k;self.j=j;self.e=e;self.l=l=k+3*j;self.t=t=deg(l)+e;self.g=g
        self.ex=ax+4*j-wx
        self.ey=ay+4*(l-3)-wy
        self.c=2*t-k*self.ex-j*self.ey-1
        self.sign=(-1)**(k*self.ex+j*self.ey+t-1)
        self.d=deg(k)+e
        self.case=(k,j,e,int(g),ax,ay,wx,wy)
        self.blocks=[]
        assert self.c>=0 and k*ax+j*ay>=2*self.d
        for q,w,E in [(1,wx,self.ex),(3,wy,self.ey)]:
            if not w:continue
            n=k-(q==1);z=j-(q==3);m=E+1
            v=t-m-deg(l-q)
            assert m>=0 and n>=1 and z>=0
            kids=[]
            for h in range(w):
                H=fetch(n,z,v-h,g and n>=3)
                if H.dim:kids.append((h,H))
            if kids:self.blocks.append((q,m,w,kids))
        self.dims=[H.dim for q,m,w,kids in self.blocks for h,H in kids]
        self.width=sum(self.dims)
        self.dim=self.width
        C=np.eye(self.width,dtype='int64')
        used=0
        if goal is None:goal=hinv(k,j,e,g)
        for i in range(num):
            if self.dim<=goal or self.c==0:break
            A=self.at(points(k,j,i),self.c)@C%P
            C=C@ker(A)%P
            self.dim=C.shape[1];used=i+1
        self.C=C
        if progress:say(name,'case',*self.case,'d,c',self.d,self.c,'inputs',self.dims,'sets',used,'left',self.dim,'goal',goal)
        assert self.dim>=goal
    def jets(self,Z,r):
        return self.at(Z,self.c+r)[self.c:]@self.C*self.sign%P
    def at(self,Z,R):
        k,j=self.k,self.j
        v=[]
        for q,m,w,kids in self.blocks:
            gains=[ZERO(R,H.dim) for h,H in kids]
            for a in (Z[:k] if q==1 else Z[k:]):
                X=tuple(x for x in Z[:k] if x!=a);Y=tuple(x for x in Z[k:] if x!=a)
                F=prod(pow(x-a,self.ex,P) for x in X)*prod(pow(y-a,self.ey,P) for y in Y)%P
                U=tuple(inv(u-a) for u in X);V=tuple(inv(y-a) for y in Y)
                for M,(h,H) in zip(gains,kids):
                    assert h<w
                    T=H.value(U+V,h+1)
                    shift=sprod([(-u,self.ex-H.ex) for u in U]+[(-v,self.ey-H.ey) for v in V],h+1)
                    u=[(sum(pow(x,b+1,P) for x in U)+3*sum(pow(y,b+1,P) for y in V))*inv(H.l)%P for b in range(h+1)]
                    # coefficient of delta^i in (a+delta)^r
                    powers=[1]+[0]*h
                    coeff=ZERO(h+1,h+1)
                    for i in range(h+1):
                        L=shift
                        for _ in range(h-i):L=muls(L,u,h+1)
                        v0=fall(h,i)*inv(prod(range(m+1,m+i+1)))%P
                        for b in range(i+1):
                            for c in range(i+1-b):coeff[b,c]+=v0*L[i-b-c]%P
                    coeff=coeff%P@T%P
                    A=np.array([[comb(i,b)*pow(a,i-b,P)%P if i>=b else 0 for b in range(h+1)] for i in range(R)],dtype='int64')
                    M+=(A@coeff%P)*F%P
            v+=gains
        return np.hstack(v)%P if v else ZERO(R,0)
