"""Exact highest-weight penalty map for a single arbitrary high CF (p=2, N=2n).
North k-body contact in monomials, south-pole spectator tensors modulo the
explicit first-order row kernel. Coefficients use unnormalized polynomial rows.
"""
from spin import *
from functools import lru_cache
from itertools import permutations, product
from collections import Counter, defaultdict
from time import monotonic
CHANNELS={
 3:{(0,1,2):1},
 4:{(0,1,4,5):1},
 5:{(0,1,4,7,8):1},
 6:{(0,1,5,6,10,11):49,(0,1,4,7,10,11):283,(0,1,4,7,9,12):-20}}
def sg(p):return (-1)**sum(x>y for x,y in combinations(p,2))
def compact(m):
    a=m//2
    if m%2:return a*a-a-1
    return a*a-2*a
def refdeg(m):return m*(m-1)+compact(m)
def excess(n,L,k):
    return (n-k)*(5*n-3)+L+sum(next(iter(CHANNELS[k])))-refdeg(2*n-k)
def tidy(X):return {z:v for z,v in X.items() if v}
@cache
def blocks(k):
    B=defaultdict(int)
    for s in permutations(range(k)):
        a=tuple(sorted(i+j for i,j in enumerate(s)))
        B[a]+=sg(s)
    return {u:c*prod(fac(n) for n in Counter(u).values()) for u,c in B.items() if c}

def parts(n,maxi,k):
    if n==0:
        yield ()
        return
    if k==0:return
    for i in range(min(maxi,n),0,-1):
        if n-i>(k-1)*i:continue
        for v in parts(n-i,i,k-1):yield (i,)+v
@cache
def smallsym(k,j):
    # coefficient e_j(z_1,z_1,...,z_k,z_k), with sign from the cross differences.
    if k==0:return [((),1)] if j==0 else []
    return [((u,)+a, c*((1,-2,1)[u])) for u in range(max(0,j-2*k+2),min(2,j)+1) for a,c in smallsym(k-1,j-u)]
@lru_cache(maxsize=140000)
def northcoeff(b,lam):
    if not lam:return blocks(len(b)).get(b,0)
    k=len(b)
    if b[0]<0 or b[-1]>2*(k-1)+2*len(lam):return 0
    # Check the minimal partial sums for Delta^2 times a polynomial.
    if any(sum(b[:i])<i*(i-1) for i in range(1,k+1)):return 0
    return sum(c*northcoeff(tuple(sorted(x-y for x,y in zip(b,u))),lam[1:])
               for u,c in smallsym(k,lam[0]) if all(x>=y for x,y in zip(b,u)))

def prod(v):
    a=1
    for x in v:a*=x
    return a

@lru_cache(maxsize=18000)
def northvec(k,P,m,R,d,lam):
    """North evaluation as a sparse covector on the high-row input weights.
    The first column slot is the high row. R lists k-1 ordinary north rows.
    U_s is scaled by m+2 in both hemispheres.
    """
    val=defaultdict(int)
    shift=(d,)+tuple(i-l for l,i in R)
    # Antisymmetrize the remaining labels. The high input is fixed by d.
    for target,z in CHANNELS[k].items():
        for i,a in enumerate(target):
            h=a-d
            if not 0<=h<=P:continue
            rest=target[:i]+target[i+1:]
            total=0
            def rec(j,left,inputs,scale):
                nonlocal total
                if j==k-1:
                    total+=scale*northcoeff(tuple(sorted(inputs)),lam)
                    return
                l,t=R[j]
                for u,y in enumerate(left):
                    b=y-shift[j+1]
                    if not 0<=b<=P:continue
                    w=b*(m+2)-P*t if l else 1
                    if w:rec(j+1,left[:u]+left[u+1:],inputs+[b],scale*(-1)**u*w)
            rec(0,rest,[h],1)
            val[h]+=z*(-1)**i*total
    return tuple(tidy(val).items())

# The monomial coordinate d >= -1 is encoded as 2*d+1 for a multiplication
# and 2*d+2 for z^{d+1} partial. The index 0 corresponds to partial.
def lab(d,der):return 2*d+1+der
def decode(t):return (t-1)//2,int(t%2==0)
def appendrow(mask,h):
    assert h>=0
    if (mask>>h)&1:return mask,0
    return mask|(1<<h),(-1)**((mask>>h).bit_count())
def rowterms(row,j):
    d,a,b=row
    if a+j*b:yield lab(d+j,0),a+j*b
    if b:yield lab(d+j,1),b
def multiply(rows,lam):
    """Given ordered rows, symmetrically right-compose by monomial exponents
    lam padded by zeros. Value is the sparse integer exterior expansion."""
    if not rows:
        return {0:1} if not lam else {}
    if len(lam)>len(rows):return {}
    # In a compact ordering, most interior choices die by Pauli exclusion.
    ordered=tuple(sorted(range(len(rows)),key=lambda i:rows[i]))
    r=tuple(rows[i] for i in ordered)
    s=sg(ordered)
    L=lam+(0,)*(len(rows)-len(lam))
    data={(0,L):s}
    for R in r:
        new=defaultdict(int)
        for (mask,Q),v in data.items():
            for i,j in enumerate(Q):
                if i and j==Q[i-1]:continue
                J=Q[:i]+Q[i+1:]
                for h,a in rowterms(R,j):
                    m,t=appendrow(mask,h)
                    if t:new[m,J]+=v*a*t
        data=tidy(new)
        if not data:break
    return {mask:v for (mask,_),v in data.items()}

def southrow(P,m,orb):
    l,i=orb
    if not l:return m-i,1,0
    u=m+2-i
    return u-1,P*u,-(m+2)
@lru_cache(maxsize=6500)
def outs(P,m,S,lam):
    return multiply(tuple(southrow(P,m,r) for r in S),lam)

@cache
def monomial_basis(M,e):
    """All independent formal exterior monomials at given excess."""
    if e<0:return ()
    out=[]
    def visit(start,r,left,pre):
        if not r:
            if left==0:out.append(pre)
            return
        for i in range(start,2*(e+M+3)):
            low=sum((j-1)//2 for j in range(i,i+r))
            if low>left:break
            visit(i+1,r-1,left-(i-1)//2,pre+(i,))
    visit(0,M,compact(M)+e,())
    return tuple(out)
def bmask(indices):return sum(1<<i for i in indices)
@cache
def relations(M,e):
    v=e+compact(M)-compact(M-1)-(M-2)
    R=[]
    if v<0:return ()
    for t in range(v+1):
        for S in monomial_basis(M-1,v-t):
            rows=tuple((d,1-b,b) for d,b in map(decode,S))
            out=defaultdict(int)
            for k in range(M):
                a=M-1-k
                L=multiply(rows,(1,)*k)
                for mask,intval in L.items():
                    for j,c in rowterms((t+a-1,-2*a,1),0):
                        m,z=appendrow(mask,j)
                        if z:out[m]+=c*z*(-1)**(M-1+k)*intval
            R.append(tidy(out))
    return tuple(R)
def quotient(Y,B,M,E,q=None,debug=False):
    rel=relations(M,E)
    if not rel:return Y
    order={j:i for i,j in enumerate(B)}
    R=np.zeros((len(B),len(rel)),dtype=Y.dtype)
    for i,eq in enumerate(rel):
        for m,v in eq.items():R[order[m],i]=v if not q else v%q
    if debug:print('quotient',M,E,'input',len(B),'rels',len(rel),flush=True)
    A=matrix(R.T,q)
    # Use fraction-free elimination; FLINT returns a common denominator.
    if q:
        U,r=A.rref()
        d=1
    else:U,d,r=A.rref()
    X=Y.copy()
    keep=np.ones(len(B),bool)
    for row in U.tolist()[:r]:
        a=next(i for i,z in enumerate(row) if z)
        keep[a]=False
        for j,z in enumerate(row):
            if z and j!=a:X[j]-=int(z)*Y[a]
    if not q and int(d)!=1:X+= (int(d)-1)*Y
    return X[keep]%q if q else X[keep]

def southsectors(s,k,E):
    """M southern rows nearly compact. The unoccupied set has k+2 labels."""
    if E<0:return
    o=s.orbs;M=s.N-k
    south=tuple(southrow(s.P,s.m,c) for c in o)
    ords=tuple(sorted(range(len(o)),key=lambda j:south[j]))
    shifts=[south[j][0] for j in ords]
    def rec(prefix,i,n,z):
        if n==0:
            rest=tuple(x for x in range(len(o)) if x not in prefix)
            yield tuple(sorted(prefix)),rest,z
            return
        for j in range(i,len(o)-n+1):
            if sum(shifts[j:j+n])>z:break
            yield from rec(prefix+(ords[j],),j+1,n-1,z-shifts[j])
    yield from rec((),0,M,compact(M)+E)

@lru_cache(maxsize=65000)
def hweight(P,m,l,d,J):
    # scale depends only on the high level. Entire result integral.
    x=sum((z*cfweight(P,m,l,d+l,b) for b,z in J),Q(0))*fall(m+2*l,l)
    assert x.denominator==1
    return x.numerator

def sector(s,k,debug=False,raw=False):
    n,L=s.n,s.L;q=s.q
    M=s.N-k;E=excess(n,L,k)
    if E<0:return {} if raw else np.empty((0,s.size),s.dtype)
    B=[bmask(I) for I in monomial_basis(M,E)]
    order={j:i for i,j in enumerate(B)}
    Y=np.zeros((len(B),s.size),s.dtype)
    t=monotonic()
    nsec=0
    for South,Other,z in southsectors(s,k,E):
        S=tuple(s.orbs[j] for j in South)
        for lam in parts(z,2*k,M):
            A=outs(s.P,s.m,S,lam)
            if not A:continue
            nsec+=1
            X=np.zeros(s.size,s.dtype)
            for H in combinations(Other,3):
                if H not in s.ix:continue
                i=s.ix[H];d=int(s.shifts[i])
                if d>max(max(a) for a in CHANNELS[k]) or d not in s.blocks:continue
                I=tuple(t for t in Other if t not in H)
                R=tuple(s.orbs[t] for t in I)
                J=northvec(k,s.P,s.m,R,d,lam)
                if not J:continue
                sign=sg(H+I+South)
                offset=0
                for l,C in s.cols.items():
                    if -l<=d<=s.m+l:
                        v=sign*hweight(s.P,s.m,l,d,J)
                        if v:
                            if q:v%=q
                            X[offset:offset+len(C)]+=C[:,i]*v
                    offset+=len(C)
            if q:X%=q
            if not X.any():continue
            for mask,z1 in A.items():
                if q:z1%=q
                Y[order[mask]]+=X*z1
        if q:Y%=q
    if raw:return {(None,key):row for key,row in zip(B,Y) if row.any()}
    T=quotient(Y,B,M,E,q,debug)
    if debug:print('  k E',k,E,'channels',nsec,'rows',len(B),'->',len(T),'time',round(monotonic()-t,2),flush=True)
    return T

def test(n,L,q=None,debug=False):
    t=monotonic()
    s=Spin(n,L,q)
    screens=[sector(s,k,debug) for k in CHANNELS]
    A=np.empty((0,s.size),s.dtype)
    r=[]
    for U in screens:
        A=np.vstack([A,U])
        r.append(matrix(A,q).rank())
    print('n L',n,L,'q',q,'inputs',s.size,'rows',[len(T) for T in screens],'ranks',r,'survive',s.size-r[-1],
          'time',round(monotonic()-t,2),flush=True)
    return s,A
def clear():
    northvec.cache_clear();northcoeff.cache_clear();outs.cache_clear();hweight.cache_clear()
if __name__=='__main__':
    args=sys.argv[1:]
    if args:
        n,L=map(int,args[:2])
        test(n,L,None if len(args)<3 else int(args[2]),True)
    else:
        for n in range(4,9):
            for L in range(0,max(2,n-4)+1):
                test(n,L)
            clear()
