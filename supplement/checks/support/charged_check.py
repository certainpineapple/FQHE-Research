"""Exact independent algebra checks for charged_locality and top/central holes.

Run with python -B charged_check.py. Standard library only. The four grouping
coefficients are the small certificate used in the injection proof. Other
finite checks audit formulas, not a substitute for the general arguments.
"""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from itertools import permutations, combinations, product, combinations_with_replacement
from math import comb, prod, factorial

if not __debug__:
    raise SystemExit("Assertions required. Do not use -O.")


def sign(p):
    return (-1) ** sum(x > y for i, x in enumerate(p) for y in p[i+1:])


def fall(n, r):
    return prod(n-i for i in range(r))


@lru_cache(None)
def delta2(k):
    out = defaultdict(int)
    perm = [(a, sign(a)) for a in permutations(range(k))]
    for a, u in perm:
        for b, v in perm:
            out[tuple(x+y for x, y in zip(a, b))] += u*v
    return {e: c for e, c in out.items() if c}


def grouping():
    for mu, target, expected in [
        ((1, 1, 1), (0, 1, 2), 132),
        ((1, 2, 1), (0, 1, 2, 6), -684),
        ((1, 1, 2), (0, 1, 2, 5), 3240),
        ((1, 2, 2), (0, 1, 2, 5, 8), 22392),
    ]:
        k = sum(mu)
        # Direct determinant with columns labelled by the electron.
        rows = [(i, r) for r, a in enumerate(mu) for i in range(a)]
        val = 0
        for a in permutations(range(k)):
            v = sign(a)
            inp = []
            for j, t in enumerate(target):
                i, r = rows[a[j]]
                inp.append(t+r-i)
                v *= fall(t+r, r)
            val += v*delta2(k).get(tuple(inp), 0)
        assert val == expected, (mu, val)
        print("B determinant", mu, target, val)
        rmin = k*(k-1) + sum(comb(i, 2) for i in mu) - sum(target)
        assert rmin == mu[1]+2*mu[2]
        options = [a for a in product(range(k+1), repeat=3) if sum(a) == k
                   and max(a)-min(a) <= 1 and a[1]+2*a[2] == rmin]
        assert options == [mu]


def det(A):
    A = [list(map(Q, r)) for r in A]
    n = len(A)
    d = Q(1)
    for i in range(n):
        nz = next((j for j in range(i, n) if A[j][i]), None)
        if nz is None:
            return Q(0)
        if nz != i:
            A[i], A[nz] = A[nz], A[i]
            d = -d
        x = A[i][i]
        d *= x
        for j in range(i+1, n):
            if not A[j][i]:
                continue
            y = A[j][i]/x
            for l in range(i, n):
                A[j][l] -= A[i][l]*y
    return d


def multiply(a, b):
    z = [0]*(len(a)+len(b)-1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            z[i+j] += u*v
    return z


def zeros_form(xs):
    a = [1]
    for x in xs:
        a = multiply(a, [-x, 1])
    return a


def holes():
    ntests = 0
    for m, h in [(5, 1), (6, 2), (7, 3), (10, 4)]:
        for shift in (0, 1, 5):
            xs = [i*i+shift+1 for i in range(m-h)]
            disc = prod(b-a for a, b in combinations(xs, 2))
            assert disc
            E = [[x**j for j in range(m)] for x in xs]
            # All choices, including non-consecutive ones.
            for empty in combinations(range(m), h):
                A = E + [[int(i == j) for j in range(m)] for i in empty]
                keep = [j for j in range(m) if j not in empty]
                V = [[x**j for j in keep] for x in xs]
                assert det(A) == sign(keep+list(empty))*det(V)
                L = zeros_form(xs)
                C = [[L[i-j] if 0 <= i-j < len(L) else 0
                      for j in range(h)] for i in empty]
                assert det(A) == disc*det(C)
                ntests += 1
            # General simultaneous shifts of a functional (top coupling).
            sig = [3**(i*i % 17) + (i+shift)**3 for i in range(m+h+1)]
            A = E + [[sig[i+j+2] for j in range(m)] for i in range(h)]
            C = [[sum(v*sig[i+j+l+2] for l, v in enumerate(zeros_form(xs)))
                  for j in range(h)] for i in range(h)]
            assert det(A) == disc*det(C)
            # Check the complementary sign in the single-hole contraction.
            if h == 1:
                lam = [(-1)**(m-1-l)*sig[m+1-l] for l in range(m)]
                e = [1]
                for x in xs:
                    e = multiply(e, [1, x])
                assert (-1)**(m-1)*det(A) == disc*sum(a*b for a, b in zip(lam, e))
    print("ordinary evaluation determinants and complementary signs", ntests, "passed")


def toeplitz():
    count = 0
    for k, h in [(1, 1), (2, 1), (3, 1), (1, 3), (2, 2), (3, 2), (4, 1)]:
        d = 2*k+2*h-1
        seen = set()
        for cols in combinations(range(k+d), d):
            # Multivariate minors by exterior expansion, no floating point.
            states = {(0, (0,)*(k+1)): 1}
            for i in range(d):
                nxt = defaultdict(int)
                for (mask, exp), val in states.items():
                    for j, l in enumerate(cols):
                        if mask >> j & 1 or not (0 <= l-i <= k):
                            continue
                        s = (-1)**((mask >> (j+1)).bit_count())
                        a = list(exp)
                        a[l-i] += 1
                        nxt[mask | (1 << j), tuple(a)] += s*val
                states = {p: a for p, a in nxt.items() if a}
            assert states
            form = {e: v for (_, e), v in states.items()}
            r = tuple(l-i for i, l in enumerate(cols))
            lead = tuple(r.count(i) for i in range(k+1))
            weight = lambda e: sum(i*i*a for i, a in enumerate(e))
            assert form[lead] == 1 and all(e == lead or weight(e) > weight(lead) for e in form)
            assert lead not in seen
            seen.add(lead)
            count += 1
        assert len(seen) == comb(d+k, k)
    print("coefficient-wise Toeplitz minors", count, "passed")


def S_identity():
    for n in range(2, 6):
        a = defaultdict(int)
        T = 2*(n-1)
        for powers, v in delta2(n).items():
            for i, x in enumerate(powers):
                p = list(powers)
                p[i] += 2
                a[tuple(p)] += (T-x)*v
            for i, j in combinations(range(n), 2):
                p = list(powers)
                p[i] += 1
                p[j] += 1
                a[tuple(p)] += 2*v
        assert not any(a.values())
    print("S identity on Delta^2 checked coefficient-wise, N=2..5")


def Lagrange(i, x):
    return prod(Q(x-c, i-c) for c in (1, 2, 3) if c != i)


def replacement():
    count = 0
    for m in range(4, 13):
        for h in (1, 2, 3):
            N, F, mu = 3*m-h, 7*m-2*h-5, m-3
            T = 2*(N-1)
            for d in range(-2, mu+2):
                for r in range(3):
                    if not (0 <= d+r < m):
                        continue
                    def p(b):
                        x = b+d
                        return prod(x+j for j in range(1, r+1))*prod(F-x+j for j in range(1, 3-r))
                    cw = Q(p(2)-2*p(1)+p(0), 2)
                    def lift(b):
                        return cw*prod(b+d+2-F-u for u in (1, 2, 3))
                    R = [(T-b)*p(b+2) + lift(b) for b in range(T+1)]
                    assert all(R[i+3]-3*R[i+2]+3*R[i+1]-R[i] == 0 for i in range(T-2))
                    assert all(lift(b) == 0 for b in range(T+1) if b+d+2 > F)
                    count += 1
            for j in (2, 3):
                for b in range(-3, T+5):
                    t = b+3-T
                    cw = prod(Q(1, j-c) for c in (1, 2, 3) if j != c)
                    R = (T-b)*Lagrange(j, t)+cw*(t-1)*(t-2)*(t-3)
                    assert R == (Lagrange(2, t) if j == 2 else 0)
    print("upper mask and order cancellation", count, "row tests passed")


def grade(ds, h0):
    k = len(ds)
    vals = [0]
    for i, d in enumerate(sorted(ds, reverse=True)):
        vals.append(vals[-1]+d-h0-4*(k-i-1))
    return max(vals), -vals.index(max(vals))


def grade_checks():
    # Include rows invalid at the low end if they were lowered without transfer.
    tested = ties = 0
    for ds, h0 in [
        ((-2, 5), 0), ((-2, -1, 12), 0), ((-2, 6, 7), 0),
        ((-2, -1, 11, 14), 0), ((-2, 4, 9, 13), 0),
        ((-2, -1, 15, 18), 3), ((-2, -1, 0, 4, 18), 1),
    ]:
        size = len(ds)
        F = h0+6*(size-1)
        assert sum(ds)+size*(size-1) <= size*F//2
        u, nb = grade(ds, h0)
        assert u > 0 and 1 <= -nb < size
        b, a = -nb, size+nb
        assert ds[a-1] <= h0+4*(a-1) and ds[a] > h0+4*a
        for weights in product(range(5), repeat=a*b):
            if not any(weights):
                continue
            shifted = list(ds)
            for z, t in enumerate(weights):
                i, j = divmod(z, b)
                shifted[i] += t
                shifted[a+j] -= t
            g = grade(shifted, h0)
            assert g < (u, nb), (ds, weights, g)
            assert sum(shifted) == sum(ds) and min(shifted) >= -2
            ties += int(g[0] == u)
            tested += 1
    print("linear-cap positive transfers", tested, "passed, including", ties, "ties in u")


def edge_checks():
    count = 0
    for r, s, e, f in product(range(3), range(3), range(5), range(5)):
        # Expand at x/z=0 the expression
        # (z-x)^6 x^r z^s d_x^r d_z^s [x^e z^(f-4) (z-x)^(-2)].
        coef = defaultdict(int)
        for n in range(15):
            c = (n+1)*fall(e+n, r)*fall(f-6-n, s)
            for j in range(7):
                if n+j < 15:
                    coef[n+j] += c*(-1)**j*comb(6, j)
        other = defaultdict(int)
        for l, t in product(range(r+1), range(s+1)):
            c = comb(r, l)*comb(s, t)*fall(e, r-l)*fall(f-4, s-t)
            c *= (-1)**t*factorial(1+l+t)
            for i in range(5-l-t):
                other[l+i] += c*(-1)**i*comb(4-l-t, i)
        assert all(coef[j] == other[j] for j in range(15))
        assert all(coef[j] == 0 for j in range(5, 15))
        assert coef[0] == fall(e, r)*fall(f-6, s)
        count += 1
    print("linear-cap edge expansions by two formulas", count, "passed")


def gamma14():
    # Independent maximum-Y extraction of Gamma_0 on the three minimum rows.
    # The internal Delta_3^2 is expanded first, followed by its confluent
    # evaluation at a common center. No use of dmin or the 01 contraction code.
    def mincols(n):
        p = n//3-1
        b = [(d, r) for d in range(-2, p) for r in range(3) if d+r >= 0]
        return [b+[(p, i) for i in p2] for p2 in combinations(range(3), 2)]
    X, Y = mincols(14), mincols(11)
    a = [[0]*3 for _ in range(3)]
    for i, src in enumerate(X):
        for h in combinations(range(14), 3):
            s = sum(src[v][0] for v in h)
            assert s <= 8
            if s != 8:
                continue
            rem = [src[v] for v in range(14) if v not in h]
            j = Y.index(rem)
            for x, c in delta2(3).items():
                b = [22+y for y in x]
                e = [z+src[v][0] for z, v in zip(b, h)]
                w = prod(fall(z, src[v][1]) for z, v in zip(b, h))
                V = prod(v-u for u, v in combinations(e, 2))
                assert V % 2 == 0
                a[j][i] += c*(-1)**((sum(h)-36) % 2)*w*(V//2)
    assert a == [[132, 144, -1584], [0, 132, 108], [0, 0, 132]]
    assert det(a) == 132**3
    print("Gamma_0 from 14 to 11", a, "det", det(a))


def inequalities():
    for h in range(1, 13):
        for k in range(1, 23):
            m = 12*k+2*h+6
            N, F = 3*m-h, 7*m-2*h-5
            assert m+2*k == 2*(7*k+h)+6
            assert F == 84*k+12*h+37
            assert (N-5*h-18)//36 == k
            m = max(m, 6*k+3*h-2)
            r, delta = 3*k+2*h-2, 2*k+2*h-1
            assert m+h >= 2*r+2 and r == k+delta-1
            for a0 in range(k+1):
                for a1 in range(k+1-a0):
                    a = (a0, a1, k-a0-a1)
                    d = (2*k-a0, m-a1, m-a[2])
                    assert sum(d) == 2*m+k
                    assert all(d[i] >= 2*k-a[i] and
                               2*sum(d)+d[i]-delta >= k-a[i] for i in range(3))
    print("dimension bounds and slot bookkeeping sanity checks passed")


if __name__ == "__main__":
    grouping()
    S_identity()
    replacement()
    holes()
    toeplitz()
    edge_checks()
    grade_checks()
    gamma14()
    inequalities()
    print("All checks passed.")

