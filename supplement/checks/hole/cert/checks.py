"""Cross-check using physical spherical orbitals, without reusing the cap matrices."""
from fractions import Fraction as R
from functools import lru_cache
from math import prod
from itertools import combinations,product
from collections import defaultdict
from sympy import Matrix,Symbol,symbols,expand,factor,simplify,Poly
from compare import sign, rep, basis, X

def L(q,a,x):
    return prod(R(x-i,a-i) for i in range(1,q+1) if a!=i)

def orbitals(q,p,mu):
    N=q*(mu+q)-1
    P=p*(N-1)
    F=P+mu
    @lru_cache(None)
    def W(r,s,b):
        if not s:return prod(b-i for i in range(r))
        d=s-1-r
        return R((F-b-d)*W(r,s-1,b)-(P-b)*W(r,s-1,b+1),mu+2*r-s+1)
    # U_{r,s} z^b = W(r,s,b) z^{b+s-r}.
    for r in range(q+1):
        for s in range(mu+2*r+1):
            d=s-r
            for b in range(P+1):
                x=b+d
                if x<0 or x>F:assert W(r,s,b)==0
                if s:
                    assert x*W(r,s,b)-b*W(r,s,b-1)==s*W(r,s-1,b)
    for j in range(1-q-mu,q-1):
        d=mu+j
        order=range(max(-d,j,0),q)
        rows=tuple((r,d+r) for r in order)
        for r,s in rows:
            def rem(b):
                return (P-b)*W(r,s,b+2)+(W(q,s+3,b) if r==q-1 else 0)
            values=[rem(b) for b in range(q+1)]
            for _ in range(q): values=[v-u for u,v in zip(values,values[1:])]
            assert values==[0]
            assert all(rem(b)==0 for b in range(-d-2))
            for y in range(1,j+3):
                b=y+F-d-2
                expected=W(r,s,b+2) if y==j+1 else 0
                assert rem(b)==expected
    # Calculate the projection of the true-orbital correction onto
    # every out-of-range coordinate as a matrix in the interpolation basis.
    for j in range(q-1):
        d=mu+j
        A=Matrix([[W(r,d+r,P-j+y) for r in range(j,q)] for y in range(j+1,q+1)])
        B=Matrix([[(j+2-y)*W(r,d+r,P-j+y)+(W(q,d+r+3,P-j-2+y) if r==q-1 else 0)
                    for r in range(j,q)] for y in range(1,j+3)])
        C=B*A.inv()
        assert C==Matrix(j+2,q-j,lambda i,l:int(i==j and l==0))
    # Insert out-of-range coordinates, and antisymmetrize the pair shifts.
    v=X(q)
    closure=defaultdict(int)
    for i,(j,a) in enumerate(v):
        if j<0:continue
        for b in range(1,j+3):
            d=mu+j
            A=Matrix([[W(r,d+r,P-j+y) for r in range(j,q)] for y in range(j+1,q+1)])
            lift=A.inv()[q-1-j,a-j-1]*W(q,d+q-1+3,P-j-2+b)
            c=(j+2-b)*L(q,a,b)+lift
            row=v[:i]+((j+2,b),)+v[i+1:]
            if c and len(set(row))==len(v):closure[tuple(sorted(row))]+=sign(row)*c
    for i,k in combinations(range(len(v)),2):
        a=list(v)
        for t in (i,k):a[t]=(a[t][0]+1,a[t][1])
        if len(set(a))==len(a) and any(r<=j for j,r in a):closure[tuple(sorted(a))]+=p*sign(a)
    closure={u:c for u,c in closure.items()if c}
    if q==3:
        assert p==2
        assert {rep(u):c for u,c in closure.items()}=={
            '123/123/3//2':-1,'123/123//23':2,'123/13/23/2':2,
            '123/23/12/3':2,'123/23/13/2':-2,'123/23/23/1':1,'23/123/123':2}
    else:
        assert {rep(u):c for u,c in closure.items()}=={
            '12/2//1':-1,'2/12/1':p,'12//12':p}
    # L+ on the physical columns and the extra direction, using [d/dz,D].
    def raise1(v):
        result=defaultdict(int)
        for i,(j,a) in enumerate(v):
            if j==-1:continue # a row lowered into the frozen filled block
            d=mu+j
            for y in range(1,q+1):
                c=(y+F+1)*L(q,a,y+1)-(y+F+1-d)*L(q,a,y)
                a1=v[:i]+((j-1,y),)+v[i+1:]
                if len(set(a1))==len(v):result[tuple(sorted(a1))]+=sign(a1)*c
        return {s:w for s,w in result.items() if w}
    target=basis(q,1)
    physical=lambda u:all(a>j for j,a in u)
    pure=[u for u in basis(q,2) if physical(u)]
    assert len(pure)==q
    D=[]
    for vector in [{u:1} for u in pure]+[closure]:
        col=defaultdict(int)
        for u,w in vector.items():
            for t,c in raise1(u).items():col[t]+=c*w
        assert all(t in target and physical(t) for t,c in col.items() if c)
        D.append([col[t] for t in target])
    M=Matrix(D).T
    assert M.rank()==M[:,:-1].rank()==2
    print('q p mu N',q,p,mu,N,'physical orbitals and quotient OK. Highest weights at e=2: pure, augmented',len(pure)-2,len(pure)-1)

def contact():
    a,b,v,x,y,p=symbols('a b v x y p')
    G=v**6*x**2*y**2*(x-v)**2*(y-v)**2*(y-x)**2*(a*v**2+b*(x-v/2)*(y-v/2))
    assert Poly(G,v,x,y).coeff_monomial(v**6*x**5*y**7)==b
    assert Poly(G.subs(v,1),x,y).coeff_monomial(x**2*y**4)==a+b/4
    X=3+1/p
    ell=16*(X-1)*(-b/4)+(12*X-8)*(a+b/4)
    assert simplify(ell-(12*X-8)*a-(2-X)*b)==0
    lam=(4*p+2)/(3*p+1)
    assert simplify((a+b/4)-lam*(-a+b/4)-ell/(4*X))==0
    print('contact exchange',factor(lam),'at p=2',lam.subs(p,2))

def char(q,s,e=4):
    part=[1]+[0]*e
    for _ in range(q):
        for j in range(1,e+1):
            for i in range(j,e+1):part[i]+=part[i-j]
    a=[0]*(e+1)
    for u in product(range(-e-2,e+3),repeat=q):
        if sum(u)!=s:continue
        f=(sum(t*t for t in u)-s)//2
        for i in range(f,e+1):a[i]+=part[i-f]
    # Independent count of exterior labels by finite dynamic programming.
    k=q*(e+1)+q*(q-1)//2+s
    labels=sorted(j-r for r in range(q) for j in range(k+e+2))
    dp=[[0]*(e+1) for _ in range(k+1)]
    dp[0][0]=1
    for z in labels:
        for i in range(k-1,-1,-1):
            h=z-labels[i]
            if h<0:continue
            for j in range(e-h+1):dp[i+1][j+h]+=dp[i][j]
    assert dp[k]==a
    print('q s',q,s,'character',a)
if __name__=='__main__':
    for p in (1,2,3,4,7):
        for mu in (3,5):orbitals(2,p,mu)
    for mu in (1,2,3,5,7):orbitals(3,2,mu)
    contact()
    for q in (2,3):
        for s in range(q):char(q,s)
    print('All cross-checks passed.')

