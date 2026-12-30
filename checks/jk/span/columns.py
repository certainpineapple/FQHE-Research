"""Integer coefficient probes for the three local families.

Exact mode verifies each recursion's span over Q; lower-bound mode
only selects actual probe rows, never used to infer an upper bound.
"""
import sys
from pathlib import Path
sys.dont_write_bytecode=True
exact=True
from flint import fmpz_mat,nmod_mat,fmpq_mat
from functools import cache
from math import comb,prod
from itertools import combinations
from collections import defaultdict
prime=65521
def sgn(u):
    return (-1)**sum(a>b for i,a in enumerate(u) for b in u[i+1:])
def base(k):return k*(k-1)//2+sum([-2,-1,-1][:k])+sum(j//3 for j in range(max(0,k-3)))
@cache
def labels(k,e):
    def rec(k,s,h= -2,t=2):
        if k==0:
            if s==0:yield ()
            return
        for g in range(h,s//k+1):
            for i in range(max(t if g==h else 0,-g),3):
                for L in rec(k-1,s-g,g,i+1):yield ((g,i),)+L
    return tuple(rec(k,base(k)+e-k*(k-1)//2))
@cache
def choose(n,k):
    return comb(n,k) if n>=0 else (-1)**k*comb(k-1-n,k)
def add(out,key,c):
    if c:
        out[key]=out.get(key,0)+c
        if not out[key]:del out[key]
def extend(out,V,c):
    for t,v in V.items():add(out,t,c*v)
@cache
def rise(T,j):
    # Multiply by e_j on the side where the powers z^a stand.
    V={}
    for I in combinations(range(len(T)),j):
        u=tuple((h+(i in I),r) for i,(h,r) in enumerate(T))
        if len(set(u))==len(u):add(V,tuple(sorted(u)),sgn(u))
    return V
@cache
def factor(T,q,j):
    # product_i (1-z_i/Y)^q
    if not j:return {T:1}
    V={}
    for b in range(1,j+1):
        c=choose(q,b)
        if c:extend(V,nonempty(T,b,j),c)
    return V
@cache
def nonempty(T,b,j):
    if b==0:return {T:1} if j==0 else {}
    V={}
    for i in range(1,min(j-b+1,len(T))+1):
        for U,c in rise(T,i).items():
            extend(V,nonempty(U,b-1,j-i),(-1)**i*c)
    return V
@cache
def retained(T,q,j):
    # derivatives on retained particles against Y
    if not j:return {T:1}
    if not T:return {}
    V={}
    h,t=T[0]
    for u in range(j+1):
        for s in (range(1,min(t,u,q)+1) if u else [0]):
            c=(-1)**s*choose(q,s)*(comb(u-1,s-1) if u else 1)
            for a,b in retained(T[1:],q,j-u).items():
                A=((h+u,t-s),)+a
                if A[0] not in a:add(V,tuple(sorted(A)),sgn(A)*b*c)
    return V
def deriv(T):
    V={}
    for i,(h,t) in enumerate(T):
        U=T[:i]+((h-1,t),)+T[i+1:]
        if h+t and len(set(U))==len(U):add(V,tuple(sorted(U)),(h+t)*sgn(U))
    return V
def pivots(A):
    if not A.nrows() or not A.ncols():return []
    m,r=nmod_mat(A,prime).rref()
    piv=[]
    j=0
    for i in range(r):
        while not m[i,j]:j+=1
        piv.append(j)
        j+=1
    return piv
def sub(A,I=None,J=None):
    if I is None:I=range(A.nrows())
    if J is None:J=range(A.ncols())
    if not len(I) or not len(J):return fmpz_mat(len(I),len(J))
    return fmpz_mat([[A[i,j] for j in J] for i in I])
def certify(A,I):
    B=sub(A,I)
    J=pivots(B)
    K=[i for i in range(A.ncols()) if i not in J]
    if not J:
        assert not any(any(s) for s in A.tolist())
        return
    X,q=sub(B,None,J).solve(sub(B,None,K)).numer_denom()
    assert sub(A,None,J)*X==q*sub(A,None,K)
def rows(V,n,exact=True):
    if not V:return fmpz_mat(0,n)
    A=fmpz_mat(V)
    I=pivots(A.transpose())
    if exact and len(I)<min(A.nrows(),n):certify(A,I)
    return sub(A,I)
def rank(A):return len(pivots(A))
def stack(A,B):
    if not A.nrows():return B
    if not B.nrows():return A
    return fmpz_mat(A.tolist()+B.tolist())
def H(T,b,kind,p,shift=0):
    # All generators in left convention, derivatives divided by factorials.
    out={}
    k=len(T)
    q=p if kind=='D' else p//2
    for i,(h,t) in enumerate(T):
        j=k-1+h-b
        if j<0:continue
        U=T[:i]+T[i+1:]
        for m in range(j+1):
            c0=(-1)**(k-1+i)
            for A,c in retained(U,q,m).items():
                extend(out,single(A,j-m,t,q,m if kind=='D' else 0,shift),c*c0)
    return out
@cache
def single(A,j,t,q,m,shift=0):
    if t==0:return {u:c*(-1)**j for u,c in rise(A,j).items()}
    V={}
    for l in range(j+1):
        f=choose(q*(len(A)+3*shift)-l-m,t)
        if f:
            for B,c in factor(A,q,l).items():
                extend(V,factor(B,1-q,j-l),c*f)
    return V
@cache
def lin(k,e,l,typ,p):
    A=labels(k,e)
    B=labels(k-1,l) if l>=0 else labels(k,e-1)
    idx={u:i for i,u in enumerate(B)}
    M=fmpz_mat(len(B),len(A))
    for j,T in enumerate(A):
        for v,c in (deriv(T) if l<0 else H(T,base(k)+e-base(k-1)-l,typ,p)).items():
            M[idx[v],j]=c
    return M
def cleanup():
    for fn in (rise,retained,single,nonempty,factor,lin):fn.cache_clear()
families=types=(('D',2),('J',2),('D',1))
def delta(k):return base(k)-base(k-1)
def block(A,x,n=None):
    if n is None:n=A.ncols()//len(types)
    return sub(A,None,range(x*n,(x+1)*n))
def joined(As):
    if any(A.nrows() for A in As):
        return fmpz_mat([sum(r,[]) for r in zip(*(A.tolist() for A in As))])
    return fmpz_mat(0,sum(A.ncols() for A in As))
@cache
def trip(k,e,l,typ,p):
    b=base(k)+e-base(k-3)-l
    A=fmpz_mat(len(labels(k-3,l)),len(labels(k,e)))
    for a in range((b+2)//3,e+delta(k)+1):
        i=e+delta(k)-a
        for u in range((b-a+1)//2,min(a,i+delta(k-1),b-a)+1):
            v=b-a-u
            j=i+delta(k-1)-u
            if v<0:continue
            w=1 if a==v else 3 if a==u or u==v else 6
            A+=w*lin(k-2,j,l,typ,p)*lin(k-1,i,j,typ,p)*lin(k,e,i,typ,p)
    return A
def tr(A,k,e,l,q=1):
    fn=trip if q==3 else lin
    return joined([block(A,x)*fn(k,e,l,t,p) for x,(t,p) in enumerate(types)])
def singlepart(k,e,j,b,q=1):
    l=e-1 if b==None else base(k)+e-b-base(k-q)
    if l<0 or (b!=None and b<0):return []
    A=joint(k if b==None else k-q,l,j-(q==3))
    if not A.nrows():return []
    return tr(A,k,e,-1 if b==None else l,q).tolist()
@cache
def joint(k,e,j):
    n=len(labels(k,e))*len(types)
    d=base(k)+e
    if d<0:return fmpz_mat(0,n)
    if k==1:
        return fmpz_mat([[int(U[0][1]==0) for U in labels(k,e)]*len(types)])
    if k==3 and j==1:
        if d==0:return joint(k,e,0)
        return rows(singlepart(k,e,j,None),n,exact)
    V=singlepart(k,e,j,None)
    for q in ([1] if j==0 else [3] if k==3*j else [1,3]):
        for b in range(d-max(0,base(k-q)),(2*q*d+k-1)//k-1,-1):
            V+=singlepart(k,e,j,b,q)
    A=rows(V,n,exact)
    if retained.cache_info().currsize>12000:
        for fn in (rise,retained,single,nonempty,factor):fn.cache_clear()
    return A
def cutrows(k,e,j,alpha=None,gamma=None,pair=None,hw=False):
    d=base(k)+e
    V=singlepart(k,e,j,None) if hw else []
    for q,cap in [(1,alpha),(3,gamma)]:
        if cap is not None:
            for b in range(cap+(4*j if q==1 else 4*(k-3))+1,d-max(0,base(k-q))+1):
                V+=singlepart(k,e,j,b,q)
    if pair is not None:
        for a in range(pair//2+4*j+1,d-base(k-1)+1):
            for b in range(pair+8*j-a+1,d-a-base(k-2)+1):
                W=singlepart(k-1,d-a-base(k-1),j,b)
                if W:V+=tr(fmpz_mat(W),k,e,d-a-base(k-1)).tolist()
    return V
