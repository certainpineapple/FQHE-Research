"""Paper I, A09. Exact six-particle weight slices and multiplet counts.

Run with Python 3.12 (standard library only). All ranks are computed over Q.
In particular, the degree caps on both allowed determinant columns are
checked here, rather than supplied as dimensions.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from math import gcd, comb

if not __debug__:
    raise RuntimeError("The checks use assertions. Run without -O.")


def weight_counts(k, flux, stop):
    """Coefficients of product_{a=0}^N_phi (1+x q^a) at x^k."""
    W = [[0]*(stop+1) for _ in range(k+1)]
    W[0][0] = 1
    for a in range(flux+1):
        for j in range(k, 0, -1):
            for d in range(a, stop+1):
                W[j][d] += W[j-1][d-a]
    return W[k]


def rank(rows):
    """Compute the rational rank of sparse rows by integer elimination."""
    piv = {}
    for row in rows:
        u = {i:v for i,v in row.items() if v}
        while u:
            i = min(u)
            if i not in piv:
                piv[i] = u
                break
            w = piv[i]
            a,b = u[i],w[i]
            g = gcd(a,b)
            u = {j:(b//g)*u.get(j,0)-(a//g)*w.get(j,0) for j in u.keys() | w.keys()}
            u = {j:v for j,v in u.items() if v}
            g = gcd(*u.values())
            if g>1:
                u = {j:v//g for j,v in u.items()}
    return len(piv)

# Eq. (22) in the labeled Slater convention at p = 2.
ell = {(0,1,5,6,10,11):49,(0,1,4,7,10,11):283,(0,1,4,7,9,12):-20}


def physical_kernel(N_phi):
    """Highest weights with the lower-body orders, plus the rank-one test at m=33."""
    bounds = {3:5, 4:12, 5:21}
    sectors = defaultdict(list)
    for a in combinations(range(N_phi+1),6):
        if sum(a)<=3*N_phi and all(sum(a[:k])>=bounds[k] for k in bounds):
            sectors[sum(a)].append(a)
    out = {}
    for m,cols in sorted(sectors.items()):
        rows = defaultdict(dict)
        for i,a in enumerate(cols):
            for j,r in enumerate(a):
                if r>0 and (j==0 or r-1>a[j-1]):
                    b = a[:j]+(r-1,)+a[j+1:]
                    rows[b][i]=r
        if m==33:
            rows["ell"] = {i:ell.get(a,0) for i,a in enumerate(cols)}
        dim = len(cols)-rank(rows.values())
        if dim:
            out[3*N_phi-m] = dim
    return out


def total(d):
    return sum((2*L+1)*r for L,r in d.items())


def parity(p):
    return (-1)**sum(a > b for i, a in enumerate(p) for b in p[i+1:])


perms = {p: parity(p) for p in permutations(range(6))}


@lru_cache(None)
def delta_square(beta):
    """Coefficient in det[z_j^i] squared. Symmetry permits a sorted beta."""
    return sum(sign * perms.get(tuple(b - k for b, k in zip(beta, pi)), 0)
               for pi, sign in perms.items())


def local_columns(alpha):
    """Coefficients of the two row determinants in the A09 row formula at p = 2."""
    shifts = (-1, 0, 0, 1, 1, 2)
    u = v = 0
    for pi, sign in perms.items():
        beta = tuple(alpha[j] - d for j, d in zip(pi, shifts))
        if min(beta) < 0 or max(beta) > 10:
            continue
        # Rows 0, 2 and 4 differentiate. In the last row, replacing z^2
        # by z^2 E multiplies each coefficient by its input exponent.
        t = sign * beta[0] * beta[2] * beta[4] * delta_square(tuple(sorted(beta)))
        u += t
        v += t * beta[5]
    return u, v


def allowed_columns():
    table = {a: local_columns(a) for a in combinations(range(13), 6) if sum(a) == 33}
    assert rank(dict(enumerate(row)) for row in table.values()) == 2
    for j in (0, 1):
        assert sum(weight * table[a][j] for a, weight in ell.items()) == 0
        raised = defaultdict(int)
        for a, row in table.items():
            if not row[j]:
                continue
            assert all(sum(a[:k]) >= c for k, c in [(3, 5), (4, 12), (5, 21)])
            for i, degree in enumerate(a):
                if degree and (not i or a[i-1] < degree - 1):
                    key = a[:i] + (degree-1,) + a[i+1:]
                    raised[key] += degree * row[j]
        assert not any(raised.values())
    return table


def capped_rank(table, flux):
    return 2 - rank(dict(enumerate(v)) for a, v in table.items() if a[-1] > flux)


def rotation_kernel(flux, table):
    w = weight_counts(6, flux, 3*flux)
    out = {3*flux-33: capped_rank(table, flux)}
    for m in range(34, 3*flux+1):
        if w[m] > w[m-1]:
            out[3*flux-m] = w[m] - w[m-1]
    return out


def check_witness():
    value = 0
    z = (0, 0, 0, 1, 1, 1)
    for perm in perms:
        x = [z[i] for i in perm]
        prod = (x[0]-x[3]) * (x[1]-x[4])
        for i in range(3):
            for j in range(3, 6):
                prod *= (x[i]-x[j])**2
        value += prod
    assert value == 72


if __name__ == '__main__':
    check_witness()
    table = allowed_columns()
    assert [capped_rank(table, f) for f in (11, 12, 26)] == [1, 2, 2]
    cases = [(11, {0: 1}, {0: 1}), (12, {3: 2, 2: 1, 1: 3}, {3: 2, 2: 2, 1: 4})]
    for N_phi, physical, averaged in cases:
        assert physical_kernel(N_phi) == physical
        assert rotation_kernel(N_phi, table) == averaged
        print("N=6, N_phi=", N_phi, "H", physical, total(physical), "B", averaged, total(averaged))
    assert comb(12, 6) - 1 == 923
    w = weight_counts(6, 26, 33)
    assert (w[32], w[33]) == (163, 199)
    forbidden = w[33] - capped_rank(table, 26)
    assert forbidden == 197
    print("N=12, N_phi=26: local multiplets", w[32], "+", forbidden - w[32], "=", forbidden)
    print("A09 passed.")
