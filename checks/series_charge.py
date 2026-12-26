"""Exact checks for A04, B02--B07. Run with python -B checks/series_charge.py."""
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from fractions import Fraction
import sympy as s
from contact import parts

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def local():
    p=s.Symbol('p')
    # Relative expansion in three independent offsets around (-1,0,1).
    e=s.symbols('e:3')
    u=(-1,0,1)
    poly=s.Poly(1,*e)
    for i,j in combinations(range(3),2):
        v=(e[j]-e[i])/(u[j]-u[i])
        factor=sum(s.ff(p,k)*v**k/factorial(k) for k in range(5))
        poly=s.Poly.from_dict({a:b for a,b in (poly*s.Poly(factor,*e)).terms()
                               if sum(a)<=4},e)
    def entry(a):
        return poly.coeff_monomial(tuple(a))*prod(factorial(v) for v in a)
    def sign(x):
        return (-1)**sum(i>j for i,j in combinations(x,2))
    vals=[]
    for d in (0,1):
        vals.append(s.factor(sum(sign((i,j,k))*u[i]**d*
                    entry([d*(a==i)+(a==j)+2*(a==k) for a in range(3)])
                    for i,j,k in permutations(range(3)))))
    assert s.expand(vals[0]-3*p*(3*p-2)*(3*p+5)/4)==0
    assert s.expand(vals[1]-27*p**2*(p-1)/2)==0
    print("triple jets / 2^p:",vals)
    for p in range(1,10):
        b=Fraction(18*p*(p-1),(3*p-2)*(3*p+5))
        assert 0<=b<p
        for n in range(2,36):
            for d in range(1,n//3+1):
                assert p*(2*n-1)>2*d*b+(n-3*d)*Fraction(p-1,2)
            assert p*2*n>b+(n-1)*Fraction(p-1,2)
    print("interpolation factors positive")


def six():
    # Build the *symmetric quotient* directly, with no p-dependent basis.
    labels=[a for a in parts(6,18)
            if all(sum(a[:k])>=d for k,d in [(3,2),(4,6),(5,11)])]
    ix={a:i for i,a in enumerate(labels)}
    rows=list(parts(6,17))
    d=s.zeros(len(rows),len(ix))
    for i,a in enumerate(rows):
        for j,v in enumerate(a):
            b=tuple(sorted(a[:j]+(v+1,)+a[j+1:]))
            if b in ix:
                d[i,ix[b]]+=v+1
    K=s.Matrix.hstack(*d.nullspace())
    assert K.shape==(74,3)
    def ev(r,x,y):
        return sum((K[ix[t],:] for j in range(r+1)
                    if (t:=tuple(sorted((0,0,j,r-j,x,y)))) in ix),s.zeros(1,3))
    C=sum((ev(6,j,12-j) for j in range(13)),s.zeros(1,3))
    B=ev(6,5,7)
    A=ev(12,2,4)-B/4
    to_cab=s.Matrix.vstack(C,A,B).inv()
    for p in range(1,10):
        h=p-1
        @cache
        def take(a,b=()):
            # Expand all factors (z_j-z_i)^h with i the next index.
            # Each step fixes the corresponding exponent in the quotient.
            if not a:
                return K[ix[tuple(sorted(b))],:] if tuple(sorted(b)) in ix else s.zeros(1,3)
            early=a[0]
            cap=[v-h for v in a[1:]]
            out=s.zeros(1,3)
            def row(j,t,rest,w):
                if j==len(cap):
                    if sum(b)+t >= (0,0,0,2,6,11,18)[len(b)+1]:
                        out[:,:]=out+w*take(tuple(rest),b+(t,))
                    return
                for r in range(max(0,-cap[j]),min(h,t)+1):
                    row(j+1,t-r,rest+[cap[j]+r],w*(-1)**r*comb(h,r))
            row(0,early,[],1)
            return out
        def meas(i,j):
            return take((0,p-1,2*p+i,3*p+1-i,4*p+1+j,5*p+2-j))*to_cab
        a00,a01,a10,a11=(meas(i,j) for i,j in product(range(2),repeat=2))
        assert a00==s.Matrix([[0,0,-s.Rational(1,4)]])
        assert a10==-(p+5)*a00
        assert a01+(p+1)*a00==s.Matrix([[0,1,s.Rational(1,4)]])
        assert a11+(p+1)*a01-4*(p+1)*a00==s.Matrix([[1,0,0]])
        ell=(3*p+1)**2*a11+(9*p**3+43*p**2+19*p+1)*a01-4*(p-1)**2*(2*p+1)*a00
        x=3+s.Rational(1,p)
        assert ell==p**2*s.Matrix([[x*x,12*x-8,2-x]])
        a=-ell[2]/ell[1]
        ratio=(2*a+s.Rational(1,2))/(s.Rational(1,2)-2*a)
        assert ratio==2*(x-1)/x
        print("p",p,"ell on (C,A,B)",list(ell),"D20/D11",ratio)


def transfer():
    # Compare to a direct scalar contraction of the Vandermonde input weights.
    for p,q in product(range(1,6),range(1,5)):
        x=3+s.Rational(1,q)
        u=s.Matrix([[x,2-x]])
        v=s.Matrix([x,x-2])
        R=s.diag(1,0)
        S=s.Matrix([[-p-3-x,x],[-x,x-2]])
        for n in range(3,8):
            for word in product((0,1), repeat=n-2):
                mat=u
                # S_p = S_q + (q-p) R
                states={None:s.S.One}
                for letter in word:
                    mat=mat*(S if letter else R)
                    nxt={}
                    for t,w in ([(0,q-p),(s.Rational(1,q),-q),(1,-1)] if letter else [(0,1)]):
                        nxt[t]=nxt.get(t,0)+w*sum(val*(1+2*t/x if b is None else 1+t+b)
                                                  for b,val in states.items())
                    states=nxt
                assert (mat*v)[0]/x**2==sum(vv*(1+2*b/x) for b,vv in states.items())
    print("R/S against direct paired input weights passed")


def small_pair():
    """B.66 by differentiating the two remaining columns before factoring."""
    x, y, p = s.symbols("x y p")
    d = y-x
    G = (x*y)**(2*p)*d**p
    c = (p-1)/2
    U = lambda z, g: z*g.diff(z)-c*g
    values = s.Matrix([x*U(y, G)-y*U(x, G),
                       U(x, y**2*G.diff(y))-x**2*U(y, G).diff(x)])
    A = s.Matrix([[-(2*p-c), 2*p], [3*p*(2*p-c), -2*p*(p-1)]])
    assert (values/G-A*s.Matrix([d, x*y/d])).applyfunc(s.cancel).is_zero_matrix
    assert s.factor(A.det()+2*p*(2*p-c)*(2*p+1)) == 0
    print("N=4 two-hole highest weights passed")


def spin_multiplicities():
    from collections import Counter
    extra = {4: {2: 1, 0: 1}, 5: {2: 1, 1: 2}, 6: {2: 1, 1: 1, 0: 3}, 7: {1: 1}}
    for n in range(4, 81):
        visible = Counter(l for a, t in [(0, n), (2, n-2), (1, n-3)]
                          for j in range(t, -1, -2) for l in range(abs(a-j), a+j+1))
        ordinary = Counter(list(range(n, -1, -2))+list(range(n-2, -1, -2))
                           +list(range(1, n+1)))
        more = Counter(list(range(2, n-1))+list(range(1, n-2))+list(range(n-4, -1, -2)))
        assert visible == ordinary+more
        dim = lambda c: sum((2*l+1)*v for l, v in c.items())
        assert dim(ordinary) == comb(2*n+2, 2)
        assert dim(visible) == (9*n**2-11*n+8)//2
        total = visible+Counter(extra.get(n, {}))
        if n <= 8:
            assert dim(total) == [60, 100, 144, 189, 248][n-4]
    print("B.33 and B.64 spins through n=80 passed")


if __name__=="__main__":
    small_pair()
    spin_multiplicities()
    local()
    transfer()
    six()
