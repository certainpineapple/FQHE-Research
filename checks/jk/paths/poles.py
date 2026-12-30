"""One scalar channel. Formal collision checks over Q[a,b] for report.md."""
from functools import cache
from math import factorial, comb
import sympy as sy
from sympy.polys.rings import ring
from sympy import QQ

R, a, b = ring("a,b", QQ)
A = 1-a
T = A*(1-2*b)
D = A*A*(1-4*b) + 2*b*(b-a*a)
H = 2*(2-a)*T-D

# Each term in a column means (derivative order, coordinate power, weight).
X = [[(2, 0, 1)], [(1, 0, 1)], [(2, 1, 1)]]
Y = [[(0, 0, 1)], [(1, 1, 1)], [(2, 2, 1)]]
MINUS = [(2, 1, 1), (1, 0, 2+a)]
PLUS = [(2, 3, 1), (1, 2, a-10), (0, 1, 24)]


def calc(z, cols, change=0):
    """G with an additive change in the 22 moment on each edge."""
    n = len(z)

    @cache
    def moment(r):
        if not any(r):
            return R.one
        i = next(k for k in range(n) if r[k])
        rr = list(r)
        rr[i] -= 1
        q = R.zero
        for j in range(n):
            if j == i:
                continue
            d = QQ(1, z[i]-z[j])
            for ii in range(rr[i]+1):
                for jj in range(rr[j]+1):
                    w = rr[:]
                    w[i] -= ii
                    w[j] -= jj
                    c = (-1)**ii * comb(rr[i], ii)*comb(rr[j], jj)*factorial(ii+jj)
                    c *= d**(ii+jj+1)
                    # Mixed cumulant of order (1+ii,jj).
                    k = (a**ii if not jj else b*a**(ii+jj-1))*c
                    if ii == 1 and jj == 2:
                        k += change*d**4
                    q += k*moment(tuple(w))
        return q

    # Laplace expansion with equal order words combined before differentiation.
    partial = {(tuple(range(n)), ()): R.one}
    for u in z:
        out = {}
        for (J, word), v in partial.items():
            for k, j in enumerate(J):
                for order, e, c in cols[j]:
                    if not u and e:
                        continue
                    key = (J[:k]+J[k+1:], word+(order,))
                    out[key] = out.get(key, R.zero)+v*((-1)**k*u**e*c)
        partial = out
    return sum(v*moment(word) for (_, word), v in partial.items())


def prove():
    assert calc((0, 1, 3), X) == H*QQ(35, 54)
    assert calc((0, 1, 3), X, 1) == (H-1)*QQ(35, 54)
    assert calc((0, 1, 3), Y) == (8-3*T)*QQ(1, 2)
    print('scalar H =', H)
    tests = (
        ([MINUS]+Y, [(0,1,2,4), (1,2,4,7), (1,2,3,5)]),
        ([MINUS]+Y+[PLUS], [(0,1,2,3,5), (1,2,4,7,8), (0,2,3,8,11)]),
    )
    for cols, samples in tests:
        # On the residual locus D_new=2(2-a)T, the increment is H.
        polys = [calc(z, cols, H).as_expr() for z in samples]
        gb = sy.groebner(polys, *R.symbols, domain=QQ, order='grevlex')
        assert gb.contains(sy.S.One)
        print('W%d: degrees' % len(cols), [sy.total_degree(v) for v in polys],
              'Groebner', list(gb))


if __name__ == '__main__':
    prove()
