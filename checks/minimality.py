"""Independent arithmetic checks for Paper I, A05 (Python 3.10+, standard library).

1. Direct evaluation off the diagonals and rational interpolation to them.
2. For p=2 only, two rank computations in total degrees 21 through 26.
The analytic proof does not use the output of these tests.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, prod
from random import Random

N = 5
PAIRS = tuple(combinations(range(N), 2))


def sign(exponents):
    return (-1) ** sum(exponents[i] > exponents[j] for i, j in PAIRS)


PERMS = [(s, sign(s)) for s in permutations(range(N))]


def delta(z):
    return prod(b - a for a, b in combinations(z, 2))


def derivatives(p, z, prime=None):
    """Return (partial_S Delta^p)/Delta^p for each square-free mask S."""
    values = {0: 1}
    for i, j in PAIRS:
        diff = z[j] - z[i]
        x = Fraction(1, diff) if prime is None else pow(diff, -1, prime)
        factor = {0: 1, 1 << i: -p*x, 1 << j: p*x,
                  (1 << i) | (1 << j): -p*(p-1)*x*x}
        out = defaultdict(int)
        for a, v in values.items():
            for b, w in factor.items():
                if not a & b:
                    out[a | b] += v*w
        values = out if prime is None else {i: v % prime for i, v in out.items()}
    return values


def determinant(rows):
    """Fraction-preserving elimination, with row swaps."""
    a = [list(map(Fraction, row)) for row in rows]
    value = 1
    for i in range(N):
        pivot = next((j for j in range(i, N) if a[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            value = -value
        value *= a[i][i]
        for j in range(i+1, N):
            q = a[j][i] / a[i][i]
            for k in range(i+1, N):
                a[j][k] -= q * a[i][k]
    return value


def projected_quotient(p, z, rows, jets):
    """Evaluate P=det[D_a(z_i)] Delta^p / Delta^(p-1) at distinct points."""
    c = Fraction(p-1, 2)

    def entry(row, coordinate, differentiate):
        degree, kind = row  # E_degree or D_degree from Eq. (35)
        if differentiate:
            return coordinate**degree if kind else 0
        if not kind:
            return coordinate**degree
        return -c*degree*coordinate**(degree-1) if degree else 0

    total = 0
    for mask, weight in jets.items():
        if not weight or mask.bit_count() > sum(kind for _, kind in rows):
            continue
        matrix = [[entry(row, x, mask & (1 << j)) for j, x in enumerate(z)]
                  for row in rows]
        total += determinant(matrix) * weight
    return delta(z) * total


def lift_checks():
    def rows(e, d):
        return [(a, 0) for a in e] + [(a, 1) for a in d]

    w, t, u = 40, 140, 220
    singles = (t, u, 340)
    for p in (1, 2, 3, 4, 5, 8):
        beta = Fraction(3*p+1, 2)
        for pairs in (1, 2):
            if pairs == 1:
                target = (w, w, *singles)
                tests = [rows([a], range(4)) for a in (0, 4)]
                divisor = delta(singles)**2 * prod((s-w)**2 for s in singles)
                constant = p * beta * (5*p+3) * (2*p+1)
                expected = [constant, constant * w**4]  # Eq. (46)
            else:
                target = (w, w, t, t, u)
                tests = [rows(range(3), [0, 1]), rows([0, 1], range(3)),
                         rows([1, 3], range(3)), rows(range(3), [1, 3])]
                divisor = (w-t)**6 * (w-u)**2 * (t-u)**2
                scale = -(2*p)**2
                a = scale * (u-w) * (u-t)
                b = scale * beta * (2*u-w-t)
                s13 = w*t*(w+t)
                expected = [a, b, s13*b, s13*a]  # Eq. (41)

            # Restrict P to z_j(h)=target_j+jh. Its order-L difference
            # vanishes, so samples h=1,...,L determine the value at h=0.
            length = 1 + max(10 + sum(a-d for a, d in r) for r in tests)
            got = [Fraction(0) for r in tests]
            for h in range(1, length+1):
                z = [x + j*h for j, x in enumerate(target)]
                assert len(set(z)) == N
                jets = derivatives(p, z)
                factor = (-1)**(h-1) * comb(length, h)
                for i, r in enumerate(tests):
                    got[i] += factor * projected_quotient(p, z, r, jets)
            actual = [val/divisor for val in got]
            assert actual == expected, (p, pairs, actual, expected)
        print(f"p={p}: 6 rational checks passed")


def rank(columns, prime):
    """Column elimination on sparse dictionaries over a prime field."""
    pivots = {}
    for column in columns:
        c = {key: val % prime for key, val in column.items() if val % prime}
        while c:
            j = min(c)
            if j not in pivots:
                inv = pow(c[j], -1, prime)
                pivots[j] = {a: b * inv % prime for a, b in c.items()}
                break
            mult = c[j]
            for key, val in pivots[j].items():
                reduced = (c.get(key, 0) - mult * val) % prime
                if reduced:
                    c[key] = reduced
                else:
                    c.pop(key, None)
    return len(pivots)


def coefficient_column(rows, square):
    # Expand Delta^2 with the two permutations independent. Fix a row order
    # and antisymmetrize each monomial by sorting its output exponents.
    col = defaultdict(int)
    shifts = [a-d for a, d in rows]
    differentiated = [i for i, (_, d) in enumerate(rows) if d]
    for x, weight in square.items():
        y = tuple(e+s for e, s in zip(x, shifts))
        if min(y) < 0 or len(set(y)) < N:
            continue
        col[tuple(sorted(y))] += weight * sign(y) * prod(x[i] for i in differentiated)
    return col


def point_column(rows, samples, prime):
    # Here the row (a,d) is z^a partial^d, without the shift in Eq. (35).
    terms = [(s, v, sum(d << i for (_, d), i in zip(rows, s))) for s, v in PERMS]
    return {
        index: sum(v * jets[mask] * prod(powers[i][a] for (a, _), i in zip(rows, s))
                   for s, v, mask in terms) % prime
        for index, (jets, powers) in enumerate(samples)
    }


def rank_checks():
    prime = 65521
    rng = Random(307)
    samples = []
    for _ in range(44):
        z = rng.sample(range(1, prime), N)
        powers = [[pow(x, a, prime) for a in range(12)] for x in z]
        samples.append((derivatives(2, z, prime), powers))
    square = defaultdict(int)
    for x, u in PERMS:
        for y, v in PERMS:
            square[tuple(a+b for a, b in zip(x, y))] += u*v
    square = {x: t for x, t in square.items() if t}
    candidates = defaultdict(list)
    for rows in combinations([(a, d) for a in range(12) for d in (0, 1)], N):
        candidates[20 + sum(a-d for a, d in rows)].append(rows)
    print("degree   tests   two-pair   one-pair   points   coefficients")
    for t in range(21, 27):
        d = t - 20
        two = sum(d-2*i+1 for i in range(d//2+1)) - 1
        one = sum(d-2-2*i-3*j+1 for j in range((d-2)//3+1)
                  for i in range((d-2-3*j)//2+1))
        tests = candidates[t]
        rp = rank((point_column(r, samples, prime) for r in tests), prime)
        rc = rank((coefficient_column(r, square) for r in tests), 1000003)
        print(f"{t:6} {len(tests):7} {two:10} {one:10} {rp:8} {rc:14}")
        assert rp == rc == two + one, (t, rp, rc, two, one)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    lift_checks()
    rank_checks()
