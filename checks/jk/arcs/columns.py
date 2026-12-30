"""Formal columns and exact deletion maps. Full derivatives. Requires python-flint."""
from functools import cache
from itertools import combinations
from math import comb,gcd
from pathlib import Path
import sys
import flint
from flint import fmpz_mpoly_ctx,nmod_mat,fmpz_mat
ctx=fmpz_mpoly_ctx.get(['a','b'])
a,b=ctx.gens()
one=a**0
zero=a*0
P=1000003

def sgn(u):return (-1)**sum(x>y for i,x in enumerate(u) for y in u[i+1:])

def base(k):
    return k*(k-1)//2+sum([-2,-1,-1][:k])+sum(j//3 for j in range(k-3))

@cache
def labels(k,e):
    def rec(k,s,h=-2,t=2):
        if not k:
            if not s:yield ()
            return
        for g in range(h,s//k+1):
            for i in range(max(t if g==h else 0,-g),3):
                for L in rec(k-1,s-g,g,i+1):yield ((g,i),)+L
    return tuple(rec(k,base(k)+e-k*(k-1)//2))
c=(1-a)*(1-2*b)
v22=(1-a)**2-4*b+8*a*b+2*b*b-6*a*a*b
edge=((one,-one,1-a),(one,b-1,c),(1-a,-c,v22))

def binom(n,k):
    if n>=0:return comb(n,k)
    return (-1)**k*comb(k-1-n,k)

def add(V,K,x):
    if x:
        V[K]=V.get(K,0)+x
        if not V[K]:del V[K]

@cache
def rem(T,j,t):
    """Tail expansion after a deletion. j is the remaining loss, t the derivative order on Y."""
    if j<0:return {}
    if not T:return {():one} if j==t==0 else {}
    (h,r),rest=T[0],T[1:]
    out={}
    for q in range(t+1):
        for l in range(min(r,j)+1):
            w=edge[q][l]*comb(r,l)*comb(t,q)
            for u in range(l,j+1):
                z=w*((-1)**(u-l)*binom(1-q-l,u-l))
                if not z:continue
                L=(h+u,r-l)
                for U,y in rem(rest,j-u,t-q).items():
                    if L in U:continue
                    add(out,tuple(sorted((L,)+U)),z*y*(-1)**sum(L>x for x in U))
    return out

@cache
def op(k,e,l):
    """Sparse columns of the deletion map to excess l. Negative l is the translation derivative."""
    T=labels(k,e)
    U=labels(k,e-1) if l<0 else labels(k-1,l)
    idx={u:i for i,u in enumerate(U)}
    power=base(k)+e-base(k-1)-l
    ret=[]
    for t in T:
        out={}
        for i,(h,r) in enumerate(t):
            W=t[:i]+t[i+1:]
            if l<0:
                u=t[:i]+((h-1,r),)+t[i+1:]
                if h+r and len(set(u))==k:add(out,idx[tuple(sorted(u))],one*((h+r)*sgn(u)))
            else:
                for u,x in rem(W,k-1+h-power,r).items():
                    add(out,idx[u],x*((-1)**(i+k-1)))
        ret.append(out)
    return ret

def dot(row,M):
    return tuple(sum((row[j]*x for j,x in v.items() if row[j]),zero) for v in M)

def image(R,M):
    return [u for r in R if any(u:=dot(r,M))]

def mod(f,x=7,y=11):
    if isinstance(f,int):return f%P
    return int(f(x,y))%P

def numeric(A,x=7,y=11):
    return nmod_mat([[mod(t,x,y) for t in v] for v in A],P)

def pivots(A):
    if not A.nrows() or not A.ncols():return []
    mat,r=A.rref()
    piv=[]
    j=0
    for i in range(r):
        while not mat[i,j]:j+=1
        piv.append(j)
        j+=1
    return piv

def keep(V):
    """Select useful rows only. All final lower bounds use integral polynomial minors."""
    if not V:return []
    return [V[i] for i in pivots(numeric(V).transpose())]

def bound(k,e):
    d=base(k)+e
    return d-base(k-1)-(2*d+k-1)//k

@cache
def probes(k,e):
    return keep(probe_all(k,e))

@cache
def probe_all(k,e):
    if k==1:return [tuple(one*(t[0][1]==0) for t in labels(1,e))] if e>=2 else []
    V=image(probes(k,e-1),op(k,e,-1)) if e else []
    for l in range(bound(k,e)+1):
        V.extend(image(probes(k-1,l),op(k,e,l)))
    return V


def det(B):
    if not B:return 1
    return sum(((-1)**i*e*det([r[:i]+r[i+1:] for r in B[1:]]) for i,e in enumerate(B[0]) if e),zero)

def app(j,T,center=1):
    return [(center**(h+t))*(j==t) if j<3 else ((h+t)*center**(h+t-1) if t==2 and h+t else 0) for h,t in T]

def slots(z,T,m):
    u,v,w=app(2,T,z),app(1,T,z),app(3,T,z)
    return [u,v,w] if m==3 else [u,[2*c*r+v22*s for r,s in zip(v,w)]]

@cache
def w3():
    return dot(dot(probes(1,2)[0],op(2,2,2)),op(3,1,2))

@cache
def bracket(U,m):
    def val(V):
        if len(set(V))<3:return 0
        return w3()[labels(3,1).index(tuple(sorted(V)))]*sgn(V)
    s=sum(h for h,t in U)
    if s==-3:return val(U)
    if s!=-4:return 0
    return sum((-m*t)*val(U[:i]+((h+1,t-1),)+U[i+1:]) for i,(h,t) in enumerate(U) if t)

@cache
def wt(k,e):
    """A or C centered at one and regular triple at zero, after stripping cross units."""
    m=k-3
    assert m in [2,3]
    V=[]
    for T in labels(k,e):
        ans=zero
        for I in combinations(range(k),3):
            U=tuple(T[i] for i in I)
            t=bracket(U,m)
            if not t:continue
            A=tuple(v for i,v in enumerate(T) if i not in I)
            ans+=(-1)**(sum(I)-3)*det(slots(1,A,m))*t
        V.append(ans)
    return tuple(V)


@cache
def baseM(k,e,t):
    z=1
    if t=='AT' or t=='CT':
        return [wt(k,e)]
    if t=='W':return [w3()] if e==1 else []
    if t=='V':return probes(k,e)
    if t=='C':
        return [tuple(det(slots(1,T,3)) for T in labels(k,e))]
    if t=='A':return [tuple(det(slots(1,T,2)) for T in labels(k,e))]
    if t in ('AC','AA','CC','AAA'):
        def f(T):
            return det([row for z,i in enumerate(t,1) for row in slots(z,T,2 if i=='A' else 3)])
        return [tuple(f(T) for T in labels(k,e))]
    raise ValueError(t)
target={'A':2,'C':3,'W':3,'AA':4,'AC':5,'CC':6,'AAA':6,'AT':5,'CT':6,'V':5}

@cache
def compressed(k,e,t,j,rev=0):
    """A subset of measurement rows. No completeness claim is used here."""
    if k==target[t]:
        if t=='V':return baseM(k,e,t) if e<=1 else []
        R=baseM(k,e,t)
    else:
        R=[x for l in range(j+1) for x in image(compressed(k-1,l,t,j,rev),op(k,e,l))]
    if e>0 and t not in ('W','AT','CT','V'):
        R=image(compressed(k,e-1,t,j,rev),op(k,e,-1))+R
    return keep(R[::-1] if rev else R)


@cache
def reduced(k,e):
    """A basis of the formal derivative kernel as sparse integral vectors."""
    if e==0:return None
    U=op(k,e,-1)
    V=fmpz_mat([[int(u.get(i,zero)(0,0)) for u in U] for i in range(len(labels(k,e-1)))])
    X,r=V.nullspace()
    ker=[]
    for row in X.transpose().tolist()[:r]:
        g=gcd(*map(int,row))
        ker.append({i:int(x)//g for i,x in enumerate(row) if x})
    assert len(U)==len(ker)+len(labels(k,e-1))
    return ker

@cache
def rowsM(k,e,t,j,rev):
    V=[w for typ in t.split() for w in compressed(k,e,typ,j,rev)]
    if e:
        W=reduced(k,e)
        return image(V,W)
    return V


@cache
def residual(k,e,centers):
    # Return eight times the value below. All except the last two coordinates are collapsed. At last pair (0,t),
    # read coeff t^0 omitting external units (extends B when A=0).
    assert k==2+sum(m for z,m in centers)
    assert all(abs(z) in (1,2) for z,m in centers)
    def ext(order,d):
        if d<0:return 0
        if order==0:return int(d==0)
        def S(l):return -sum(m*(2//z)**(l+1) for z,m in centers)
        if order==1:return S(d)
        return sum(S(i)*S(d-i) for i in range(d+1))-a*((d+1)*sum(m*(2//z)**(d+2) for z,m in centers))
    @cache
    def pair(t,r,p):
        return sum((2**(4-t-r+p)*(-1)**(i+j)*comb(t,i)*comb(r,j)*edge[i][j]*ext(t-i,0)*ext(r-j,i+j-1-p)
                    for i in range(t+1) for j in range(r+1)),zero)
    def val(T):
        ans=zero
        for i,(h,t) in enumerate(T):
            if h+t:continue
            for l,(g,r) in enumerate(T):
                if i==l:continue
                p=pair(t,r,g+r)
                if not p:continue
                U=T[:min(i,l)]+T[min(i,l)+1:max(i,l)]+T[max(i,l)+1:]
                ans+=(-1)**(i+l-(i<l))*p*det([w for z,m in centers for w in slots(z,U,m)])
        return ans
    return tuple(val(T) for T in labels(k,e))
