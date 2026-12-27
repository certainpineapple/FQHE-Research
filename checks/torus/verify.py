"""Exact local identities and small counting tests for paper VI (G01, G04).

Run with Python 3.9+ from the repository root:
    python -B checks/torus/verify.py

Uses only the standard library.  The finite counting checks are examples.
They do not diagnose the dimension of the unpinned bulk kernel for h > 0.
"""
from collections import deque
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod


def check(actual, expected, context):
    if actual != expected:
        raise AssertionError(f"{context}: {actual!r} != {expected!r}")


def delta(z):
    return prod(y - x for x, y in combinations(z, 2))


def local_value(z, j, t, lam):
    """Signed Laplace expansion at six distinct *ordinary* coordinates.

    The mixed log derivative of a difference can involve at most two
    different rows, so the Leibniz sum splits into singles and pairs.
    'upper' stays fixed throughout each recursion.
    """
    rows = tuple(range(6))
    inv = {(a, b): Q(1, z[a] - z[b]) for a in rows for b in rows if b != a}
    total = Q(0)
    for upper in combinations(rows, j):
        lower = tuple(a for a in rows if a not in upper)
        sign = (-1) ** sum(a > b for a in lower for b in upper)
        first = {
            a: sum((1 - lam * (b in upper)) * inv[a, b] for b in rows if a != b)
            for a in upper
        }

        @lru_cache(None)
        def weight(indices):
            if not indices:
                return Q(1)
            a, rest = indices[0], indices[1:]
            singles = first[a] * weight(rest)
            pairs = (t - 3 + lam**2) * sum(
                inv[a, b] ** 2 * weight(rest[:k] + rest[k + 1 :])
                for k, b in enumerate(rest)
            )
            return singles + pairs

        total += (
            sign
            * delta(tuple(z[a] for a in lower))
            * delta(tuple(z[a] for a in upper))
            * weight(upper)
        )
    return delta(z) * total


def confluent_value(x, y, j, t, lam):
    """Evaluate R_j(0,0,1,1,x,y) by degree-18 polynomial extrapolation."""
    return sum(
        (-1) ** (k - 1)
        * comb(19, k)
        * local_value((0, 10 * k, 1, 1 + 10 * k, x, y), j, t, lam)
        for k in range(1, 20)
    )


def restriction_row(x, y):
    """Two-pair formula at u=0, v=1 in the order alpha, beta, c."""
    d = (y - x) ** 2
    e = x * (x - 1) * y * (y - 1)
    return e**2 * d, e**2 * d * (x - Q(1, 2)) * (y - Q(1, 2)), e**3


def det3(matrix):
    (a, b, c), (d, e, f), (g, h, i) = matrix
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def check_local():
    samples = ((2, 3), (2, 4), (3, 4))
    matrix = tuple(restriction_row(*s) for s in samples)
    check(det3(matrix) != 0, True, "independent pair restrictions")
    tests = 0
    # j <= 4 gives degree <= 4 in lambda and <= 2 in t by the recursion.
    for p, lam in product((2, 4, 6), range(5)):
        t = 3 + Q(1, p)
        v3 = (t, 4 * t, -8)
        v4 = tuple(x + 3 * (lam - 2) * y for x, y in zip((t * (t + 1), 4 * t, -12 * t), v3))
        for j, vec in ((3, v3), (4, v4)):
            for (x, y), row in zip(samples, matrix):
                actual = confluent_value(x, y, j, t, lam)
                predicted = sum(a * b for a, b in zip(row, vec))
                check(actual, predicted, ("projected six-particle part", p, lam, j, x, y))
                tests += 1
            alpha, beta, c = vec
            relation = 8 * (t - 1) * (alpha - beta / 4) + 4 * t * (alpha + beta / 4) + t**2 * c
            check(relation, 0, ("six-particle relation", p, lam, j))
    return tests


def check_coefficients():
    """Compare the electronic coefficient combination on three basis vectors."""
    for p in (2, 4, 6, 8):
        t = 3 + Q(1, p)
        for a00, a01, a11 in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
            a10 = -(p + 5) * a00
            b = a01 + (p + 1) * a00
            beta = a10 + (p + 1) * a00
            c = a11 + (p + 1) * (a10 + a01) + (p + 1) ** 2 * a00
            raw = 8 * (t - 1) * (b - Q(beta, 2)) + 4 * t * b + t**2 * c
            electronic = (
                (3 * p + 1) ** 2 * a11
                + (9 * p**3 + 43 * p**2 + 19 * p + 1) * a01
                - 4 * (p - 1) ** 2 * (2 * p + 1) * a00
            )
            check(p**2 * raw, electronic, ("electronic coefficients", p, a00, a01, a11))

def difference_degree(a, b=None):
    if b is None:
        return sum((x - y) ** 2 for x, y in combinations(a, 2))
    return sum((x - y) ** 2 for x in a for y in b)


def degree_values(p, b, h, r, ell, z):
    """Compare direct divisor subtraction with the compact degree form."""
    n = 2 * b + h
    m = b + h
    u, w, y = z[:r], z[r : r + ell], z[r + ell :]
    full = 3 * u + 2 * w + y
    raw = (p * n + m) * sum(x**2 for x in full) - (p - 1) * difference_degree(full)
    removed = (
        14 * difference_degree(u)
        + 6 * difference_degree(w)
        + 2 * difference_degree(y)
        + 9 * difference_degree(u, w)
        + 4 * difference_degree(u, y)
        + 3 * difference_degree(w, y)
        + h * (2 * sum(x**2 for x in u) + sum(x**2 for x in w))
    )
    a = b - r - ell
    x1 = sum(w) + 2 * sum(u)
    x2 = sum(w) + sum(u) + sum(y)
    compact = (a - r) * (sum(x**2 for x in u) - sum(x**2 for x in y))
    compact += x1**2 + x2**2 + p * (x1 + x2) ** 2
    return raw - removed, compact, sum(x**2 for x in full)


def check_degrees():
    tests = 0
    for p, b, h in product((2, 4), range(3, 7), range(5)):
        n = 2 * b + h
        for r in range(n // 3 + 1):
            for ell in range((n - 3 * r) // 2 + 1):
                v = n - 3 * r - 2 * ell
                dim = r + ell + v
                for i in range(dim):
                    for j in range(i, dim):
                        # Basis vectors and their sums determine a quadratic form.
                        z = tuple(int(k in (i, j)) for k in range(dim))
                        raw, compact, _ = degree_values(p, b, h, r, ell, z)
                        check(raw, compact, ("degree matrix", p, b, h, r, ell, z))
                        tests += 1
                if h:
                    continue
                a = b - r - ell
                z = [0] * dim
                if r < a:
                    z[-2:] = [1, -1]
                elif r > a or r != 1:
                    z[:2] = [1, -1]
                else:
                    z[0], z[1], z[-1] = 1, -2, 1
                raw, _, loss = degree_values(p, b, h, r, ell, z)
                check(raw - loss < 0, True, ("flux decreased by one", p, b, r, ell))
    return tests


def fourier_orbits(p, b, h):
    """Enumerate the hidden integer-frequency quotient, then permute holes.

    For a difference d of frequencies at j=0, write N_phi for the flux.
    It lies in M {v : sum(v) = 0 mod D} exactly when sum(d) = q N_phi
    and all d_i = (p+1) q mod b. Start with the zero frequency class
    and generate each positive unit increment; the quotient is finite.
    """
    flux = (2 * p + 1) * b + (p + 1) * h
    initial = (0, (0,) * h)
    queue = deque([initial])
    classes = {initial}
    while queue:
        r, residues = queue.popleft()
        carry, new_r = divmod(r + 1, flux)
        for i in range(h):
            new_values = tuple(
                (x + (i == k) - (p + 1) * carry) % b
                for k, x in enumerate(residues)
            )
            key = new_r, new_values
            if key not in classes:
                classes.add(key)
                queue.append(key)
    check(len(classes), flux * b ** (h - 1), ("Fourier classes", p, b, h))
    return len({(r, tuple(sorted(xs))) for r, xs in classes})


@lru_cache(None)
def paired_span(p, b, h):
    if h == 0:
        return 2 * p + 1
    if b == 0:
        return p + 1
    return paired_span(p, b - 1, h) + paired_span(p, b, h - 1)


def check_counts():
    tests = 0
    for p, b, h in product((2, 4, 6), range(3, 6), range(5)):
        flux = (2 * p + 1) * b + (p + 1) * h
        expected = Q(flux * comb(b + h, h), b + h)
        check(paired_span(p, b, h), expected, ("paired restriction recursion", p, b, h))
        if h:
            check(fourier_orbits(p, b, h), expected, ("permutation orbits", p, b, h))
        tests += 1
    return tests


if __name__ == "__main__":
    print("Projected local restrictions:", check_local(), "exact equalities")
    check_coefficients()
    print("Electronic coefficients: passed")
    print("Quadratic degree tests:", check_degrees(), "passed, including lower-flux directions")
    print("Pinned-span counts:", check_counts(), "passed")
