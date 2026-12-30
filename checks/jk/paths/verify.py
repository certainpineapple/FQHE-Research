"""Run with python -B verify.py. Uses exact arithmetic only; no test by scanning N."""
from itertools import product, combinations
from math import comb, factorial, prod
import sympy as sp
import poles
from blocks import (R, t, q, r, three, six, extra, nine, cumul, A6, B6, B5, X, Y)

T,U,V = R.symbols
S = sp.Symbol('s')
half = sp.Rational(1,2)
points = (-1,0,1,half)


def check_log():
    x,y,u,v = sp.symbols('x y u v')
    f = (1+(x-u)/2)**2-(y*y+v*v-2*T*y*v)/4-1
    logseries = sp.Poly(sum((-1)**(j+1)*f**j/j for j in range(1,5)), x,y,u,v)
    for a,b,c,e in product(range(3), repeat=4):
        if not (1 <= a+b <= 2 and c+e <= 2):
            continue
        I = a,b,c,e
        got = logseries.coeff_monomial(I)*prod(factorial(k) for k in I)
        assert sp.expand(got-cumul(*I).as_expr()) == 0
    print('two-vortex edge log: all required cumulants verified')


def bernstein(f, axes):
    """Exact tensor product Bernstein coefficients, at the coordinate degrees."""
    ind = [a[0] for a in axes]
    p = sp.Poly(f,*ind)
    degrees = p.degree_list()
    a = p.as_dict()
    for k, (x,lo,hi) in enumerate(axes):
        # Powers of lo+(hi-lo)u converted to degree-d Bernstein form.
        d = degrees[k]
        trans = [[sum(comb(h,j)*lo**(h-j)*(hi-lo)**j*sp.Rational(comb(i,j),comb(d,j))
                      for j in range(min(h,i)+1)) for h in range(d+1)] for i in range(d+1)]
        out = {}
        for J,c in a.items():
            for i,row in enumerate(trans):
                K = J[:k]+(i,)+J[k+1:]
                out[K] = out.get(K,0)+c*row[J[k]]
        a = out
    assert len(a) == prod(d+1 for d in degrees)
    return degrees, min(a.values()), max(a.values())


def sign_test(label, f, axes, expected):
    d,lo,hi = bernstein(f, axes)
    assert (lo > 0 if expected == 1 else hi < 0)
    print(label, 'degrees', d, 'Bernstein min', lo, 'max', hi)


def edge_calibration(A,B):
    # Generic extra samples also test the two lines at their common point.
    cols = [[(k,j,1)] for j,k in X+Y]
    a,b = poles.a,poles.b
    for z,f in ((A6,A),(B6,B)):
        val = poles.calc(z,cols,-poles.D).as_expr()
        assert sp.expand(val.subs({a.as_expr():1,b.as_expr():(1+T)/2})
                         -f.subs({U:1,V:1})) == 0
        assert sp.expand(val.subs({a.as_expr():(1+U)/2,b.as_expr():half})
                         -f.subs(T,0)) == 0
    print('two scalar lines: coefficient-by-coefficient agreement for both six-block readings')
    print('six A,B at JK/direct/hard-core',
          [[f.subs({T:i,U:i*i,V:1}) for i in (-1,0,1)] for f in (A,B)])


def jacobian(label, vec, s):
    def calculate(f,i):
        v = sp.cancel(1/(1+s*(1-i*i)))
        at = {T:i,U:i*i,V:v}
        return [f.subs(at), f.diff(T).subs(at), f.diff(U).subs(at)+s*v*v*f.diff(V).subs(at)]
    entries = []
    for i in (-1,0,1):
        j = sp.factor(sp.Matrix([calculate(f,i) for f in vec]).det())
        if s == S:
            d,lo,hi = bernstein(sp.fraction(j)[0],[(S,0,sp.Rational(1,26))])
            den = sp.fraction(j)[1]
            assert hi < 0 and all(c >= 0 for c in sp.Poly(den,S).all_coeffs()) and den.subs(S,0)>0
        else:
            assert j != 0
        entries.append(j)
    print(label,'projective Jacobians at JK/direct/hard-core',entries)


def scalar_branches(label, vec):
    L = [sp.expand(f.subs({U:1,V:1})) for f in vec]
    M = [sp.expand(f.subs(T,0)) for f in vec]
    assert all(not f.has(V) for f in M)
    def minors(A,B):
        return [sp.expand(A[i]*B[j]-B[i]*A[j]) for i,j in combinations(range(3),2)]
    def preimage(A,B,x):
        P = [sp.Poly(g,x) for g in minors(A,B)]
        assert max(f.degree() for f in P) == max(sp.degree(f,x) for f in A)  # no infinity
        return sp.gcd_list([p.as_expr() for p in P],x).as_poly(x).monic().as_expr()
    for i in (-1,0,1):
        assert preimage(M,[f.subs(T,i) for f in L],U) == (1 if i else U-1)
    for i in (0,1):
        assert preimage(L,[f.subs(U,i) for f in M],T) == (T if i else 1)
    j = sp.Matrix([[w.subs(U,1),v.diff(T).subs(T,0),w.diff(U).subs(U,1)] for v,w in zip(L,M)]).det()
    assert j != 0
    # Necessity of a common zero of two projective minors. The only possible
    # real U in [-1,1] is U=1. The above gcd then forces T=0.
    p1,p2,_ = [sp.together(x).as_numer_denom()[0] for x in minors(L,M)]
    poly = sp.Poly(sp.resultant(p1,p2,T),U).exquo(sp.Poly(U-1,U))
    d,lo,hi = bernstein(poly.as_expr(),[(U,-1,1)])
    assert lo>0 or hi<0
    print(label,'node det', j, 'opposite endpoint gcds 1, node gcds r-1,t,',
          'resultant quotient degree', d[0], 'Bernstein sign', '+' if lo>0 else '-')


def avoid_node(label, vec, s):
    p = [f.subs({T:0,U:1,V:1}) for f in vec]
    sub = {U:1-(1-T*T)**2, V:1/(1+s*(1-T*T)**2)}
    polys = [sp.cancel((vec[0]*p[i]-vec[i]*p[0]).subs(sub)).as_numer_denom()[0]
             for i in (1,2)]
    if s != S:
        assert sp.degree(sp.gcd(*polys),T) == 0
        print(label, 'path avoids node: constant gcd')
        return
    res = sp.Poly(sp.resultant(*polys,T),S).primitive()[1]
    assert not res.is_zero
    power = 0
    while res.eval(0)==0:
        res = res.exquo(sp.Poly(S,S))
        power += 1
    degrees,lo,hi = bernstein(res.as_expr(),[(S,0,sp.Rational(1,26))])
    assert lo > 0 or hi < 0
    print(label, 'path avoids node: stripped s power',power,'degree',degrees[0],
          'Bernstein sign', '+' if lo>0 else '-')


def path(f,s,power):
    d = 1+s*(1-T*T)**2
    return sp.Poly(sp.cancel(f.subs({U:1-(1-T*T)**2,V:1/d})*d**power),T).as_expr()


def rank_test(A,B,H,H4,J,K,L,M):
    # With all common, nonzero n-dependent factors removed.
    for label, s in (('n>=5',S),('n=4',sp.Rational(1,20)),('n=3',sp.Rational(1,14))):
        rows = []
        for x in points:
            sub = {T:x,U:1-(1-x*x)**2,V:1/(1+s*(1-x*x)**2)}
            if label=='n=3':
                rows.append([f.subs(sub) for f in (J,K,L,M)])
            else:
                a,b,c = [f.subs(sub) for f in (A,B,H if s==S else H4)]
                rows.append([a*a,a*b,b*b,a*c if s==S else c])
        det = sp.factor(sp.Matrix(rows).det(method='domain-ge'))
        if s==S:
            pol = sp.Poly(sp.cancel(det*(16+9*S)**5),S)
            assert pol.degree()==5 and all(c<0 for c in pol.all_coeffs())
            print(label,'four-state minor * (16+9s)^5: all six coefficients negative')
        else:
            assert det != 0
            print(label,'four-state minor',det)


def main():
    assert __debug__
    poles.prove()
    check_log()
    assert three() == 4
    A,B = [six(z).as_expr() for z in (A6,B6)]
    edge_calibration(A,B)
    H,H4 = [extra(small).as_expr() for small in (False,True)]
    J = nine()[0].as_expr()
    K,L = [g.as_expr() for g in nine(outer=B5)]
    for f,g in ((A,B),(J,K)):
        for line in ({T:0},{U:1,V:1}):
            assert sp.gcd(f.subs(line),g.subs(line))==1
    print('nonzero scalar lines: all four univariate gcds equal 1')
    box = [(T,-1,1),(U,-1,1),(V,0,1)]
    sign_test('A6',A,box,-1)
    sign_test('J9',J,box,1)
    x,y = path(A,S,2),path(B,S,2)
    sign_test('six Wronskian',x*y.diff(T)-y*x.diff(T),[(T,-1,1),(S,0,sp.Rational(1,20))],1)
    x,y = path(J,sp.Rational(1,14),4)*14**4,path(L+180*K,sp.Rational(1,14),4)*14**4
    sign_test('nine Wronskian',x*y.diff(T)-y*x.diff(T),[(T,-1,1)],-1)
    for label,vec,s in (('n>=5',(A,B,H),S),('n=4',(A*A,A*B,H4),sp.Rational(1,20)),
                        ('n=3',(J,K,L),sp.Rational(1,14))):
        jacobian(label,vec,s)
        scalar_branches(label,vec)
        avoid_node(label,vec,s)
    zero,M = nine((0,1,3),A6)
    assert not zero
    rank_test(A,B,H,H4,J,K,L,M.as_expr())
    print('All exact checks passed.')


if __name__ == '__main__':
    main()
