"""Planar jets on two Landau levels.  Exact arithmetic except for printed decimals.
Run python -B checks/series_clusters.py [p ...]. V_(p-1) = 1. For the overall
product constraint we keep *all* LLL columns even when there is more than one.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement, combinations, permutations
from math import comb, factorial, prod
import sys
import sympy as s

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def parity(a):
    return (-1)**sum(i > j for i,j in combinations(a,2))


def repeats(a):
    return prod(factorial(u) for u in Counter(a).values())


def orbit(orb):
    ll,r=orb
    if not ll:
        return [(r,0,1)]
    return [(r,1,1)]+([(r-1,0,-r)] if r else [])


@cache
def coeffs(a,c):
    # (w-u)^a (w+u)^c, indexed by the exponent of u
    return tuple(sum((-1)**j*comb(a,j)*comb(c,k-j)
                     for j in range(max(0,k-c),min(a,k)+1)) for k in range(a+c+1))


@cache
def jets(pair,p):
    out=defaultdict(int)
    for i,j in permutations(range(2)):
        sign=(-1)**(i*(p+1))
        for a,b,t in orbit(pair[i]):
            for c,d,v in orbit(pair[j]):
                for k,x in enumerate(coeffs(a,c)):
                    for h,y in enumerate(coeffs(b,d)):
                        if k+h<p and x*y:
                            out[k,h,a+c-k,b+d-h]+=sign*t*v*x*y
    return [(k,h,a,b,v) for (k,h,a,b),v in out.items() if v]


@cache
def elem(i,j,p):
    if sum(r-l for l,r in i)!=sum(r-l for l,r in j):
        return 0
    # Pair symmetrizer carries 1/sqrt(2!). Normalize the top LLL contact.
    unit=s.Rational(2)**(p-2)/factorial(p-1)
    return sum(v*w*s.Rational(factorial(a+d),2**(a+d+1))
               for k,h,a,b,v in jets(i,p) for l,r,c,d,w in jets(j,p)
               if k==l and h==r and a+d==b+c)/(2*unit)


def block(n,p,degree):
    orbs=[(l,r) for l in (0,1) for r in range(degree+n+1)]
    tuples=combinations if p%2==0 else combinations_with_replacement
    I=[a for a in tuples(orbs,n) if sum(r-l for l,r in a)==degree]
    def entry(i,j):
        a,b=I[i],I[j]
        if n==2:
            return elem(a,b,p)
        assert n==3
        return sum(((-1)**((p+1)*(u+v)))*factorial(o[1])*
                   elem(a[:u]+a[u+1:],b[:v]+b[v+1:],p)
                   for u,o in enumerate(a) for v,t in enumerate(b) if o==t)
    K=s.Matrix(len(I),len(I),entry)
    G=s.diag(*[prod(factorial(r) for _,r in a)*repeats(a) for a in I])
    assert K==K.T
    return K,G,I


def lll(I,l):
    n=len(I[0])
    z=s.symbols('x:'+str(n))
    D=s.Poly(prod(y-x for x,y in combinations(z,2))**l,*z)
    idx=[i for i,st in enumerate(I) if not any(a for a,b in st)]
    x=s.Matrix([D.coeff_monomial(tuple(r for a,r in I[i]))/repeats(I[i]) for i in idx])
    assert not x.is_zero_matrix
    return idx,x


def restrict(M,idx):
    return M.extract(idx,idx)


def relative_basis(I,p):
    # Kernel of the guiding-center lowering operator, keeping the LL labels.
    rows=defaultdict(dict)
    for j,st in enumerate(I):
        for i,(l,r) in enumerate(st):
            if not r:
                continue
            t=list(st)
            t[i]=(l,r-1)
            if p%2==0 and len(set(t))<len(t):
                continue
            assert sorted(t)==t or p%2==1
            row=rows[tuple(sorted(t))]
            row[j]=row.get(j,0)+r
    m=s.zeros(len(rows),len(I))
    for i,row in enumerate(rows.values()):
        for j,w in row.items():
            m[i,j]=w
    return s.Matrix.hstack(*m.nullspace())


def projected_resolvent(H,M,idx,I,p):
    # Use all LLL constraints in this relative block. Constrained minimizers
    # can be taken at zero guiding-center COM since both P and H preserve it.
    R=relative_basis(I,p)
    Y=R.extract(idx,range(R.cols))
    lead=Y.rref()[1]
    assert all(Y[:,i].is_zero_matrix for i in range(R.cols) if i not in lead)
    U=Y[:,lead]
    F=R.T*H*R
    h=R.T*M*R
    def resolvent(t):
        V=(F+t*h).inv(method="DM")[:,lead]
        # Principal inverse and the Gram matrix of its columns.
        return V[list(lead),:], V.T*h*V
    return U,resolvent


def lift_norms(f,df,h,dh,w,x,norm):
    # Two constrained minima: A alone and A together with B.
    def norm2(a,b):
        u=a.inv()*x
        return (u.T*b*u)[0]/norm
    alone=norm2(f,df)
    both=norm2((1-w)*f+w*h,(1-w)*df+w*dh)
    assert alone>=1 and both>=1
    return max(s.Integer(4),alone,both)


def pair_trace(p):
    # Raising the guiding-center COM embeds every active relative
    # two-body block into the full degree p+2 matrix.
    K,G,_=block(2,p,p+2)
    return sum(K[i,i]/G[i,i] for i in range(K.rows))


def threshold(size,p,delta,omega,R2):
    """First n certified by the explicit majorant in D04, with error < delta/2."""
    assert size in (4,5) and (size==5 or p>=3)
    delta,omega,R2=map(Q,(delta,omega,R2))
    d=(4*(p-1) if size==5 else 2*(p-2))
    g,rho,sigma=((10,Q(2,3),Q(5,12)) if size==5 else (3,Q(0),Q(1,2)))
    D,L=d+size,p+2
    # Also ensure the exact null direction exists, with at least two
    # powers available to fill the residual degree.
    first=max(D+L+1,comb(size,2)*(p+1)+2-d)
    scale=(2**size-size-1)*comb(size,2)*omega
    def ok(n):
        # Geometric ratio bounds are monotone in n.
        if rho*Q(n+1,n+1-D)>=1:
            return False
        if (1-sigma)*Q(n+D+1,n+1)*Q(n+D+1,n+D+1-L)**2>=1:
            return False
        eta=sum(comb(n,j)*comb(D,j)*rho**(n-j) for j in range(D+1))
        a=(g-1)*eta
        if 2*a>1:
            return False
        tau=sum(Q(comb(n+D,D)*comb(n+D,r)**2,comb(n,r))*(1-sigma)**(n-r)
                for r in range(L+1))
        # Avoid rounding an upper bound on the square root.
        left=delta/2-scale*(4*a+2*R2*g*tau)
        return left>0 and left**2>32*scale**2*R2**2*g*tau
    lo,hi=first-1,first
    while not ok(hi):
        lo,hi=hi,hi*2
    while hi-lo>1:
        middle=(lo+hi)//2
        if ok(middle):
            hi=middle
        else:
            lo=middle
    assert ok(hi) and (hi==first or not ok(hi-1))
    return hi+d


def run(p):
    assert p>=1
    l=p-1
    K,G,I=block(3,p,3*l)
    T,B,J=block(2,p,l)
    ia,x=lll(I,l)
    ib,z=lll(J,l)
    a=restrict(G,ia)
    norm=(x.T*a*x)[0]
    v=s.zeros(len(J),1)
    for i,j in enumerate(ib):
        v[j]=z[i]
    g=(v.T*B*v)[0]
    assert (v.T*T*v)[0]==g
    # Check that this LLL pair has a zero-energy lift.
    C=T[:,[i for i in range(T.rows) if i not in ib]]
    assert C.row_join(T*v).rank()==C.rank()
    # The degree l two-particle relative LLL direction has one nonzero
    # spectral component. Test this statement rather than assuming it.
    D=B.inv()*T
    mu=(v.T*B*D*D*v)[0]/g
    assert mu==s.Rational((p+1)*(p+4),4) and D*D*v==mu*D*v
    w=1/mu
    # Nonzero determinant suffices since the contact quadratic form is PSD.
    U,resolve=projected_resolvent(K,G,ia,I,p)
    x=U.gauss_jordan_solve(x)[0]
    f,df=resolve(0)
    h,dh=resolve(mu)
    ea=(x.T*f.inv()*x)[0]/norm
    eab=(x.T*((1-w)*f+w*h).inv()*x)[0]/norm
    delta=s.factor(eab-ea)
    assert delta>0
    if p==2:
        assert delta==s.Rational(54130344250743,935358180945625)
    omega=pair_trace(p)
    cut5=threshold(5,p,delta,omega,lift_norms(f,df,h,dh,w,x,norm))
    four=""
    if p>=3:
        # Pair relative degree p-3 has no zero lift.
        L,M,O=block(2,p,l-2)
        assert L.rank()==L.rows
        it,y=lll(O,l-2)
        norm4=(y.T*restrict(M,it)*y)[0]
        V,g4=projected_resolvent(L,M,it,O,p)
        y=V.gauss_jordan_solve(y)[0]
        (f4,df4),(h4,dh4)=g4(0),g4(mu)
        assert f4.shape==(1,1)
        delta4=(y.T*(((1-w)*f4+w*h4).inv()-f4.inv())*y)[0]/norm4
        assert delta4>0
        cut4=threshold(4,p,delta4,omega,lift_norms(f4,df4,h4,dh4,w,y,norm4))
        four=f"  delta4={float(delta4):.10f}  m4>={cut4}"
    if p<=8:
        assert cut5==[109,159,207,253,299,344,391,438][p-1]
        if p>=3:
            assert cut4==[108,130,154,178,202,226][p-3]
    print(f"p={p}  dims={K.rows}x{T.rows}  LLL_A={len(ia)}  mu={mu}  "
          f"eA={float(ea):.10f}  delta={float(delta):.10f}  m5>={cut5}{four}",flush=True)
    return delta


if __name__=='__main__':
    for p in (map(int,sys.argv[1:]) if sys.argv[1:] else range(1,7)):
        run(p)
