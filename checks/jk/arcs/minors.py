"""Exact upper bounds and polynomial minors for the centered local images."""
from columns import *
from flint import fmpz_poly as poly
import random


def primrows(A):
    """Span of all input rows. Certification uses the integer rank whenever rows are dropped."""
    S=[]
    for r in A.tolist():
        g=gcd(*map(int,r))
        if g:S.append([int(x)//g for x in r])
    if not S:return fmpz_mat(0,A.ncols())
    A=fmpz_mat(S)
    I=pivots(nmod_mat(A.transpose(),P))
    if len(I)<min(A.nrows(),A.ncols()):assert A.rank()==len(I)
    return fmpz_mat([S[i] for i in I])


@cache
def axop(k,e,l,path,x,h):
    W=op(k,e,l)
    m=len(labels(k,e-1) if l<0 else labels(k-1,l))
    n=len(W)
    M=fmpz_mat(h*m,h*n)
    for i,t in enumerate(W):
        for j,v in t.items():
            z=v(x,x if path=='D' else 0)
            M[j,i]=z
            if h==2:
                M[j+m,i+n]=z;M[j+m,i]=v.derivative('b')(x,x if path=='D' else 0)
    return M


@cache
def fulljet(k,e,path,x,h):
    """Full separating family, including transverse Taylor coefficients up to order h-1."""
    n=len(labels(k,e))
    if k==1:
        A=fmpz_mat(h,h*n)
        for i,T in enumerate(labels(k,e)):
            if T[0][1]==0:
                for j in range(h):A[j,j*n+i]=1
        return primrows(A)
    R=[]
    for l in range(-int(e>0),bound(k,e)+1):
        U=fulljet(k,e-1,path,x,h) if l<0 else fulljet(k-1,l,path,x,h)
        if U.nrows():R.extend((U*axop(k,e,l,path,x,h)).tolist())
    if not R:return fmpz_mat(0,h*n)
    return primrows(fmpz_mat(R))


@cache
def axes(e,path,x,h):
    A=fulljet(7,e,path,x,h)
    W=reduced(7,e)
    n=len(labels(7,e));r=len(W)
    U=fmpz_mat(n*h,r*h)
    for i,v in enumerate(W):
        for j,y in v.items():
            for l in range(h):U[j+l*n,i+l*r]=y
    return primrows(A*U)

def point(i):return -1-i

def training(e,path,h,d):
    R=[]
    for i in range(d+4):
        x=point(i)
        A=axes(e,path,x,h)
        R.extend([[z*x**j for j in range(d+1) for z in r] for r in A.tolist()])
    return fmpz_mat(R)


def take(A,I,J):
    return fmpz_mat([[A[i,j] for j in J] for i in I])

def evidence(e,path,h,d,z):
    """Build z identities in x of degree d. Verify on a full interpolation set."""
    assert max(sum(r for _,r in T) for T in labels(7,e)) <= 12
    A=training(e,path,h,d)
    n=A.ncols();w=n//(d+1)
    J0=list(range(w,n))+list(range(w))
    M=nmod_mat(A,P)
    I=pivots(M.transpose())
    R=nmod_mat([[A[i,j] for j in J0] for i in I],P)
    J=[J0[i] for i in pivots(R)]
    L=[i for i in range(w) if i not in J][:z]
    assert len(L)==z
    X,q=take(A,I,J).solve(-take(A,I,L)).numer_denom()
    assert q
    C=fmpz_mat(n,z)
    for i,k in enumerate(J):
        for u in range(z):C[k,u]=X[i,u]
    for i,k in enumerate(L):C[k,i]=q
    assert take(C,L,range(z)).det()!=0
    matrices=[take(C,range(j*w,(j+1)*w),range(z)) for j in range(d+1)]
    for i in range(13+d):
        x=point(i)
        E=sum((x**j*Y for j,Y in enumerate(matrices)),fmpz_mat(w,z))
        assert axes(e,path,x,h)*E==fmpz_mat(axes(e,path,x,h).nrows(),z)
    return (A.nrows(),n,len(I),L)

xvar=poly([0,1])

@cache
def pathpow(p,q,d,path):
    if path in ('split','line'):
        return (1+xvar)**p*(1-(xvar**(2 if path=='split' else 1)))**q*4**(d-p-q)
    if path=='diag':return 4**(d-p-q)*xvar**(p+q)
    if path=='single':return 2**(d-p)*xvar**p*int(q==0)
    raise ValueError(path)

def pathmat(V,path):
    B=[]
    for row in V:
        d=max(int(v.total_degree()) for v in row if v)
        B.append([sum((pathpow(int(p),int(q),d,path)*w for (p,q),w in v.terms()),poly()) for v in row])
    return B

def polyprim(row):
    g=poly()
    for v in row:
        if v:g=v if not g else g.gcd(v)
        if g.is_one():break
    if g and not g.is_one():return g,[z//g if z else z for z in row]
    return g,row

def low(f):
    if not f:return 100000
    return next(i for i,x in enumerate(f) if x)


def bareiss(B):
    # up to nonzero constant and sign
    F=poly([1]);prev=F
    M=[]
    for row in B:
        g,w=polyprim(row);F*=g;M.append(w)
    while len(M)>1:
        _,_,i,j=min((v.degree(),int(v.height_bits()),i,j) for i,r in enumerate(M) for j,v in enumerate(r) if v)
        A=M[i];p=A[j];T=[]
        for k,r in enumerate(M):
            if k==i:continue
            w=[]
            for l,(t,s) in enumerate(zip(r,A)):
                if l==j:continue
                num=p*t-r[j]*s
                if num and not prev.is_one():
                    num,rem=divmod(num,prev);assert not rem
                w.append(num)
            T.append(w)
        M=T;prev=p
    return F*M[0][0]

def ordat(g,val):
    return low(g(xvar+val))

def rootsign(g):
    d=g.degree()
    V=[0]*(d+1)
    for i,c in enumerate(g):
        for j in range(d-i+1):V[i+j]+=c*comb(d-i,j)
    return sum(x*y<0 for x,y in zip([z for z in V if z],[z for z in V if z][1:]))

def choose_rows(B,rev=0):
    ids=list(range(len(B)))
    if rev==1:ids=ids[::-1]
    if rev==2:ids=sorted(ids,key=lambda j:sum(f.degree()+1 for f in B[j]))
    if rev>=3:
        from random import Random
        Random(rev).shuffle(ids)
    Q=nmod_mat([[int(f(7))%P for f in B[i]] for i in ids],P)
    R=pivots(Q.transpose())
    return [B[ids[i]] for i in R]

def check(B,rev=0):
    S=choose_rows(B,rev)
    assert len(S)==len(B[0])
    g=bareiss(S)
    return g//g.content()

def stat(g):
    if isinstance(g,int):return 'rank '+str(g)
    return (g.degree(),ordat(g,0),ordat(g,1),rootsign(g))


def raw(B,pick):
    J=list(range(len(B[0])))
    if pick:random.Random(pick).shuffle(J)
    V=[[r[i] for i in J] for r in B]
    I=pivots(nmod_mat([[int(f(7))%P for f in r] for r in V],P))
    return check([[r[i] for i in I] for r in V],pick),len(I)
