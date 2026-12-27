"""Independent algebra checks for the torus response paper.

Python standard library.  The pin test is a local polynomial specialization
(E(x)=x, constant center factors), not a finite-torus transport simulation.
No test of a finite sample establishes the asymptotic norm bounds.
"""
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations, product
from math import gcd, prod

MOD = 1000000007


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


@lru_cache(None)
def inv(x):
    require(x % MOD, "zero denominator in specialization")
    return pow(x, -1, MOD)


def weights(nodes, order):
    """Coefficient of x^order in each Lagrange cardinal polynomial."""
    result = []
    for a in nodes:
        coef = [1] + [0] * order
        den = 1
        for b in nodes:
            if b == a:
                continue
            den = den * (a - b) % MOD
            coef = [((coef[i-1] if i else 0) - b * coef[i]) % MOD
                    for i in range(order + 1)]
        result.append(coef[order] * inv(den) % MOD)
    return result


def state(z, eta, lower, p):
    """Expand the projected group derivatives using all partial matchings."""
    n = len(z)
    m = n // 2 + 1
    lam = n * inv(m) % MOD
    mixed = (inv(p) + lam * lam) % MOD
    upper = tuple(i for i in (0, 1) if i not in lower)
    total = 0
    for B in combinations(range(n), m - len(upper)):
        A = tuple(i for i in range(n) if i not in B)
        v = prod((z[i]-z[j])**2 for group in (A, B)
                 for i, j in combinations(group, 2))
        v *= prod(z[j]-z[i] for i in A for j in B)
        v *= prod(z[i]-eta[a] for group, pins in ((A, lower), (B, upper))
                  for i in group for a in pins)
        v %= MOD
        single = {}
        for i in B:
            single[i] = (sum((1 - lam * (j in B)) * inv(z[i]-z[j])
                             for j in range(n) if j != i)
                         - lam * sum(inv(z[i]-eta[a]) for a in upper)) % MOD

        @lru_cache(None)
        def match(indices):
            if not indices:
                return 1
            i, tail = indices[0], indices[1:]
            return (single[i] * match(tail) + mixed * sum(
                inv(z[i]-z[j])**2 * match(tail[:k] + tail[k+1:])
                for k, j in enumerate(tail))) % MOD

        total += v * match(B)
        match.cache_clear()
    return total % MOD


def check_pin(site, p=2):
    # N=8. Each electron has degree at most N+m-2 after removal of
    # Delta^(p-1), each position has degree at most m. Thus 23 points in
    # the separation and 6 points per position suffice including jets.
    eta = (-41, 13)
    n, m = 8, 5
    spectators = (101, 105, 109, 111, 117, 139)
    eps = range(7, 30)
    const = weights(eps, 0)
    derivative = weights(range(6), 1)

    @lru_cache(None)
    def contact(S, i=0, j=0):
        x = eta[site]
        y = (eta[0]+i, eta[1]+j)
        return sum(c * state((x-d, x+d) + spectators, y, S, p)
                   for d, c in zip(eps, const)) % MOD

    def dx(S):
        return sum(c * contact(S, i, 0) for i,c in enumerate(derivative))

    def dy(S):
        return sum(c * contact(S, 0, j) for j,c in enumerate(derivative))

    dxy = sum(derivative[i] * derivative[j] * contact((), i, j)
              for i, j in product(range(6), repeat=2))
    a = (-1)**(m-1) * (3 + inv(p) - 4 * inv(m)) * inv(2) % MOD
    e = eta[0] - eta[1]
    x0, y0 = dx(()), dy(())
    values = [contact(()), contact((0,)) + a * e * x0,
              contact((1,)) - a * e * y0,
              contact((0, 1)) + a * inv(e) * (dy((0,)) - dx((1,)))
              + a*a * (dxy - inv(e)*(x0-y0))]
    require(contact((site,)) != 0, "test is vacuous")
    require(not any(v % MOD for v in values), (site, [v % MOD for v in values]))
    print("pair pin", site + 1, "four corrected contacts", [v % MOD for v in values])


def boundary_tests():
    for p in range(2, 32, 2):
        D = 2*p+1
        for pair in (False, True):
            if pair:
                a, b, c = p+5, p-1, p+1
                rank, L = 4*D, 2*D
                t0, t1 = 1, 0
            else:
                a, b, c = p+1, p, p+1
                rank, L = D, D
                t0, t1 = 0, 1
            det = a*c-b*b
            require(det == rank, "determinant")
            g = Fr(c*t0*t0-2*b*t0*t1+a*t1*t1, det)
            charge = Fr((c-b)*t0+(a-b)*t1, det)
            require(charge == Fr(1,L) and g.denominator == rank, "charge")
            require(Fr(a+c-2*b, det) == Fr(2,D), "twist curvature")
            ell = (-pow(g.numerator, -1, rank)*(rank//L)) % rank
            require(gcd(ell, rank) == rank//L, "block count")
            require((ell*g+Fr(1,L)).denominator == 1, "commutator")
            for centers in range(3, 9):
                for h in ((2,) if pair else range(1,10)):
                    flux = (2*centers*D+p+1 if pair else centers*D+(p+1)*h)
                    require(centers+h*g == Fr(flux,L), "center metric")
                    if h == 2 and not pair:
                        require((Fr(flux,D)-centers)/2 == g, "background")
        # The compensated marked degree, including the d=2 case for
        # the two-defect *pinned* problem, Appendix G.
        def common(w, z):
            return (4*p+2)*w*w+4*p*w*z+(p+1)*z*z
        require(-4 + common(1, -2) - 4 - 2 == -4, "double mark")
        require(-4 - 9 + common(-1, 2) - 4 == -11, "single mark")
    print("p=2,4,...,30: center periods, Fourier blocks, mixed charges and paired degrees passed")
    print("2/5, two holes: (rank, mixed Chern, mean |charge|/e)")
    for s in range(3):
        copies = 2**(2-s)
        print(copies*5, copies, Fr(copies, copies*5))


if __name__ == "__main__":
    boundary_tests()
    for site in (0,1):
        check_pin(site)
