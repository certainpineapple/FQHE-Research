"""Finite-field certificates for relative local directions of JK."""
from local import *
from random import Random
import sys
P=65521
def deg(k):return k*(k-1)//2+sum(x for x,y in shifts(k))
@cache
def inputs(k,e,r=3):
    return tuple(formcols(k,sum(x for x,y in shifts(k,r))+e,r))
def roots2coeff(Z):
    f=[1]
    for z in Z:
        f.append(0)
        for i in range(len(f)-1,0,-1):f[i]=(f[i]-f[i-1]*z)%P
    return f  # descending, monic
def vectors(f,keys):
    k=len(f)-1
    W={}
    for t in set(t for h,t in keys):
        u=[comb(i+t+1,t+1)*f[k-i-t-1]%P if i+t+1<=k else 0 for i in range(k)]
        for h in range(-t,max(h for h,s in keys if s==t)+1):
            W[h,t]=u
            v=u[-1]
            u=[(x-v*y)%P for x,y in zip([0]+u[:-1],f[:0:-1])]
    return W
def pivot(U,col):
    a=U[col]
    i=next((i for i,v in enumerate(a) if v),-1)
    if i<0:return -1,0
    c=a[i]
    ci=pow(c,-1,P)
    del U[col]
    a=[v*ci%P for j,v in enumerate(a) if j!=i]
    for key,x in U.items():
        b=x.pop(i)
        if b: U[key]=[(v-b*w)%P for v,w in zip(x,a)]
    return i,c
def det(C):
    A={j:t[:] for j,t in enumerate(C)}
    ans=1
    for k in range(len(C)):
        i,c=pivot(A,k)
        if not c:return 0
        ans=ans*c*(-1)**i%P
    return ans
@cache
def simplify(T):
    fixed=set.intersection(*map(set,T))
    return sorted(fixed),[(tuple(o for o in t if o not in fixed),sign(tuple(int(o not in fixed) for o in t))) for t in T]
def row(k,e,f,r=3):
    T=inputs(k,e,r)
    fixed,rest=simplify(T)
    U=vectors(f,set().union(*T))
    m=1
    for key in fixed:
        i,c=pivot(U,key)
        if not c:return [0]*len(T)
        m=m*c*(-1)**i%P
    return [m*s*det([U[o] for o in t])%P for t,s in rest]
def update(R,x):
    for j,a in enumerate(x):
        if not a: continue
        if j not in R:
            b=pow(a,-1,P)
            R[j]=[v*b%P for v in x[j:]]
            return True
        x[j:]=[(v-a*u)%P for v,u in zip(x[j:],R[j])]
    return False
def erank(k,e,j=0,central=False,r=3,seed=71,limit=10**9):
    rng=Random(seed)
    n=len(inputs(k,e,r))
    R={}
    stalls=0
    for _ in range(min(n+7,limit)):
        X=rng.sample(range(P),k-(r-1)*j)
        Z=X+X[:j]*(r-1)
        if central:
            c=sum(Z)*pow(k,-1,P)
            Z=[(x-c)%P for x in Z]
        v=row(k,e,roots2coeff(Z),r)
        stalls=0 if update(R,v) else stalls+1
        if stalls>=5 or len(R)==n:break
    return len(R)
if __name__=='__main__':
    a,b,c,d=map(int,sys.argv[1:5])
    for k in range(a,b+1):
        for e in range(c+1):
            n=len(inputs(k,e))
            J=min(k//3,d)
            V={}
            for j in range(J,-1,-1):
                V[j]=n if V.get(j+1)==n else erank(k,e,j)
            print(k,deg(k)+e,e,n,*(V[j] for j in range(J+1)),flush=True)
