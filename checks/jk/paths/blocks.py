"""Two-vortex wavefunctions. Exact small determinants over Q[t,r,q].

t is the signed pairing weight, r is the retained YY coefficient (rho in
the report), q is the weight in the order-one derivative, before specialization.
All subblocks refer to the polynomial family in the report, not a fit in N.
"""
from functools import cache
from itertools import product, permutations, combinations
from math import factorial as fac, comb, prod
from sympy.polys.rings import ring
from sympy import QQ

R, t, r, q = ring("t,r,q", QQ)
alpha = (1+r)*QQ(1,2)
# Entries are (number of x derivatives, number of y derivatives, weight).
FORMS = (
    ((0,0,R.one),),
    ((1,0,R.one), (0,1,q)),
    ((2,0,R.one), (1,1,2*R.one), (0,2,r)),
    ((1,0,R.one), (0,1,R.one)),  # dx on the order-two symbol, divided by two
    ((1,0,R.one), (0,1,r)),      # dy on the order-two symbol, divided by two
    ((0,1,R.one),),
)
# Columns are (power, index in FORMS).
X = [(0,2), (0,1), (1,2)]
Y = [(0,0), (1,1), (2,2)]
A6, B6 = (0,1,2,3,4,6), (0,1,2,3,5,6)
A4, A5, B5 = (0,1,2,4), (0,1,2,3,4), (0,1,2,3,5)


@cache
def cumul(a, b, c, e):
    """d^(a+b+c+e) times the edge log derivative (xi,yi,xj,yj) at zero."""
    k = a+c
    if b+e == 0:
        return R.one*((-1)**(a+1)*QQ(fac(k-1), 2**(k-1)))
    if b+e == 2:
        return (R.one if b != 1 else -t)*((-1)**(a+1)*QQ(fac(k+1), 2**(k+1)))
    if b == e == 2:
        assert not k
        return -(1+2*t*t)*QQ(1,4)
    return R.zero


def machine(z):
    n = len(z)
    assert len(set(z)) == n

    @cache
    def moment(word):
        try:
            i = next(i for i, pair in enumerate(word) if pair != (0,0))
        except StopIteration:
            return R.one
        u, v = word[i]
        dx = int(u > 0)
        dy = 1-dx
        ans = R.zero
        for j in range(n):
            if j == i:
                continue
            x, y = word[j]
            for h, k, f, g in product(range(dx,u+1), range(dy,v+1), range(x+1), range(y+1)):
                coeff = cumul(h,k,f,g)
                if not coeff:
                    continue
                rest = list(word)
                rest[i], rest[j] = (u-h,v-k), (x-f,y-g)
                mult = comb(u-dx,h-dx)*comb(v-dy,k-dy)*comb(x,f)*comb(y,g)
                ans += moment(tuple(rest))*coeff*QQ(mult, (z[i]-z[j])**(h+k+f+g))
        return ans

    @cache
    def contracted(indices):
        ans = R.zero
        for choices in product(*(FORMS[i] for i in indices)):
            value = moment(tuple((a,b) for a,b,c in choices))
            if value:
                ans += value*prod(c for a,b,c in choices)
        return ans

    @cache
    def simple_det(cols):
        assert n == len(cols)
        words = {}
        for pi in permutations(range(n)):
            c = (-1)**sum(pi[j] < pi[i] for j in range(n) for i in range(j))
            c *= prod(z[i]**cols[j][0] for i,j in enumerate(pi))
            if c:
                indices = tuple(cols[j][1] for j in pi)
                words[indices] = words.get(indices,0)+c
        return sum((contracted(I)*c for I,c in words.items() if c), R.zero)

    def det(cols):
        # Canonical column order saves repeated minor evaluations.
        if len(set(cols)) != len(cols):
            return R.zero
        inv = sum(cols[j] < cols[i] for j in range(n) for i in range(j))
        return (-1)**inv*simple_det(tuple(sorted(cols)))
    return det


def three():
    return machine((0,1,3))(Y)


def four():
    f = machine(A4)
    return [f(X+[col]) for col in Y]


def six(z):
    return machine(z)(X+Y)


def base(col):
    return [(col[0], col[1], R.one)]


def inverse(col, m=8):
    e, k = col
    coeff = ([R.one], [m,-1], [m*(m-alpha),-2*(m-alpha),1])[k]
    return [(k-e+j,j,c) for j,c in enumerate(coeff)]


def minor(z):
    """Column sums and the two linear insertions needed in mixed charts."""
    f = machine(z)

    def det(columns):
        value = R.zero
        for terms in product(*columns):
            key = tuple((e,k) for e,k,c in terms)
            v = f(key)
            if v:
                value += v*prod(c for e,k,c in terms)
        return value

    def expand(cols):
        value = det(cols)
        u, w = 2*sum(z)*value, R.zero
        for j, terms in enumerate(cols):
            dx, dy = [], []
            for e,k,c in terms:
                if k == 2:
                    dx.append((e,3,2*c))
                    dy.append((e,4,2*c))
                if k == 1:
                    dx.append((e,0,c))
                    dy.append((e,0,q*c))
            if dx:
                u += det(cols[:j]+[dx]+cols[j+1:])
                w += det(cols[:j]+[dy]+cols[j+1:])
        return value,u,w
    return det, expand


def nine(inner=A4, outer=A5):
    """Read the -4 and -3 shifted degrees with outer coordinates inverted."""
    assert len(inner)+len(outer) == 9 and len(inner) in (3,4)
    f, ff = minor(inner)
    g, gg = minor(outer)
    low = [base(c) for c in X+Y]+[inverse(c) for c in X]
    high = [inverse(c) for c in X+Y]+[base(c) for c in X]
    h = [-2,-1,-1,0,0,0,2,1,1]
    v = w = R.zero
    for I in combinations(range(9),len(inner)):
        k = sum(h[i] for i in I)
        if k > -3:
            continue
        sign = (-1)**(sum(I)-len(I)*(len(I)-1)//2)
        U = [low[i] for i in I]
        V = [high[j] for j in range(9) if j not in I]
        if k == -4:
            f0,f1,f2 = ff(U)
            g0,g1,g2 = gg(V)
            v += sign*f0*g0
            w -= sign*(f1*g1+t*f2*g2)*QQ(1,2)
        else:
            w += sign*f(U)*g(V)
    return v,w


def mirror(vec, m):
    A,B,C = vec
    return [A, m*A-B, m*(m-alpha)*A-2*(m-alpha)*B+C]


def slide(vec):
    A,B,C = vec
    return [A, B-4*A, C-8*B+4*(4+alpha)*A]


def extra(small):
    """Alternative block: 4+4+4 for n=4 or first 4+5 for n>=5."""
    f = four()
    z = (1,2,4,7) if small else (1,2,3,4,6)
    det = minor(z)[0]

    def shift(h,j):
        out = [(h+j,j,R.one)]
        if j == 2:
            out.append((h+1,5,8*(1-q)))
        return out
    low = [shift(0,j) for j in range(3)]
    high = [shift(1,j) for j in range(3)]
    F = slide(f)
    if small:
        G = slide(mirror(f,11))
        return sum((-1)**(i+j)*F[i]*G[j]*det(low[:i]+low[i+1:]+high[:j]+high[j+1:])
                   for i,j in product(range(3),repeat=2))
    return sum((-1)**i*F[i]*det(low[:i]+low[i+1:]+high) for i in range(3))
