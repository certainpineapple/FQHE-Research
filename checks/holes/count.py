"""Exact finite checks for F03 in Paper II. Run with Python 3.9+.

Without arguments compare characters from two filtrations, test two-center
obstructions by rational arithmetic, and check the sufficient threshold.
With arguments s h, print dimensions and spin multiplicities from (F.2).
These checks do not diagonalize a Hamiltonian or certify all particle numbers.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from math import comb, factorial, prod
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def weights(t):
    """Doubled magnetic weights of B_t, empty for negative t."""
    return tuple(range(-t, t + 1, 2))


@lru_cache(None)
def power(w, k, exterior=False):
    # Ascending particle number allows repetition of one state.
    order = range(k, 0, -1) if exterior else range(1, k + 1)
    layers = [Counter({0: 1})] + [Counter() for _ in range(k)]
    for m in w:
        for i in order:
            for j, mult in layers[i - 1].items():
                layers[i][j + m] += mult
    return layers[-1]


def tensor(*factors):
    result = Counter({0: 1})
    for factor in factors:
        new = Counter()
        for m, n in result.items():
            for r, k in factor.items():
                new[m + r] += n * k
        result = new
    return result


def sym(t, k):
    return power(weights(t), k)


def exterior(mu, n):
    return power(weights(mu) + weights(mu + 2), n, True)


def spin_mult(char):
    mult = {m: n - char[m + 2] for m, n in char.items() if m >= 0}
    assert all(n >= 0 for n in mult.values())
    assert sum((m + 1) * n for m, n in mult.items()) == sum(char.values())
    return {F(m, 2): n for m, n in sorted(mult.items()) if n}


def character(s, h):
    n, mu = 2 * s + h + 4, s + h
    result = Counter()
    for r in range(h + 1):
        term = tensor(sym(s - 1, r), exterior(mu - r, n - r))
        dim = (comb(s + r - 1, r) if r else 1) * comb(n + h - 2 * r, h - r)
        assert sum(term.values()) == dim
        result.update(term)
    return result


def check_characters():
    # Test the formal two-color statement also for N' < mu'+4.
    cases = 0
    for mu in range(7):
        for n in range(2 * mu + 5):
            h = 2 * mu + 4 - n
            total = Counter()
            for a in range(n // 2 + 1):
                b = n - 2 * a
                d = (h - b) // 2
                colors = tuple(x + y for x in weights(d) for y in weights(1))
                layer = tensor(sym(a, h), power(colors, b))
                assert sum(layer.values()) == comb(h + a, a) * comb(h + 1, b)
                total.update(layer)
            assert total == exterior(mu, n), (mu, n)
            cases += 1
    print("F.26-F.27: all doubled weights in", cases, "two-color cases, mu'=0..6")

    for s in range(6):
        for h in range(7):
            n = 2 * s + h + 4
            total = Counter()
            for b in range(h % 2, h + 1, 2):
                a, d = (n - b) // 2, (h - b) // 2
                for j in range(b + 1):
                    for r in range(j + 1):
                        total.update(tensor(sym(a, h - r), sym(s - 1, r),
                                            sym(d + 1, j - r), sym(d - 1, b - j)))
            assert total == character(s, h), (s, h)
            spin_mult(total)
    print("F.2-F.3 vs F.24: all doubled weights in 42 cases, s=0..5, h=0..6")

    for n in range(4, 15):
        single = sum((sym(t, 1) for t in (n + 1, n - 1, n - 3)), Counter())
        assert single == character(n - 2, 1)
        double = (sym(2, n) + tensor(sym(4, 1), sym(2, n - 2))
                  + tensor(sym(2, 1), sym(2, n - 3)))
        assert double == character(n - 3, 2)
        assert sum(double.values()) == (9 * n * n - 11 * n + 8) // 2
    print("B.16 and B.33 (A_n only): characters agree for n=4..14")


def rank(rows, cols):
    basis = {}
    for row in rows:
        v = list(map(F, row))
        for i in range(cols):
            if v[i]:
                if i not in basis:
                    basis[i] = [x / v[i] for x in v]
                    break
                v = [x - v[i] * y for x, y in zip(v, basis[i])]
    return len(basis)


def density(j, p):
    """Expand Delta(t)^(p+1). For odd p use the full unit cube by symmetry."""
    poly = Counter({(0,) * j: 1})
    for i in range(j):
        for k in range(i):
            for _ in range(p + 1):
                new = Counter()
                for exps, coeff in poly.items():
                    for slot, sign in ((i, 1), (k, -1)):
                        exp = list(exps)
                        exp[slot] += 1
                        new[tuple(exp)] += coeff * sign
                poly = {m: c for m, c in new.items() if c}
    return poly


@lru_cache(None)
def beta_moment(gamma, a, b):
    # Integral of t^a (t-1/2)^b [t(1-t)]^(gamma-1).
    return sum(comb(b, k) * F(-1, 2) ** (b - k)
               * F(factorial(a + k + gamma - 1) * factorial(gamma - 1),
                   factorial(a + k + 2 * gamma - 1)) for k in range(b + 1))


def check_obstruction(j, p):
    """Compare the rank of all mixed differences with lower ones plus (F.17)."""
    gamma, lam = (3 * p + 1) // 2, (p + 1) // 2
    c = [prod(gamma + q * lam for q in range(n)) for n in range(j + 1)]
    poly = density(j, p)
    for degree in range(2 * j):
        # Centered basis delta^(2k)*m_exps(y-c) of total degree 'degree'.
        terms = [m for m in combinations_with_replacement(range(degree + 1), j)
                 if sum(m) <= degree and (degree - sum(m)) % 2 == 0]
        count = len(terms)
        lower, top = defaultdict(lambda: [0] * count), defaultdict(lambda: [0] * count)
        moment = []
        for col, exps in enumerate(terms):
            orbit = set(permutations(exps))
            moment.append(len(orbit) * sum(
                coeff * prod(beta_moment(gamma, a, b) for a, b in zip(exp, exps))
                for exp, coeff in poly.items()))
            for l in range(1, j + 1):
                values = defaultdict(lambda: [0] * (l + 1))
                for exp in orbit:
                    free = exp[l:]
                    if tuple(sorted(free)) != free:
                        continue
                    for r in range(l + 1):
                        # r marks at -delta/2, l-r at delta/2. Include Q' and c.
                        values[free][r] += F((-1) ** (sum(exp[:r]) + r),
                                             2 ** sum(exp[:l]) * c[r] * c[l - r])
                for free, row in values.items():
                    order = degree - sum(free) - l
                    for q in range(l + 1):
                        if order < q:
                            for r, val in enumerate(row):
                                if val:
                                    target = top if l == j else lower
                                    target[l, free, q, r][col] = val
                        row = [y - x for x, y in zip(row, row[1:])]
        lo = list(lower.values())
        full = lo + list(top.values())
        expected = rank(lo, count) + int(degree == 2 * j - 2)
        for matrix in (full, lo + [moment], full + [moment]):
            assert rank(matrix, count) == expected, (j, p, degree)


def check_centers():
    for p in (1, 2, 3, 7):
        gamma, lam = F(3 * p + 1, 2), F(p + 1, 2)
        x = 3 + F(1, p)
        a = (x - 2) / (12 * x - 8)
        assert 4 * a + 1 == (gamma + lam) / gamma * (1 - 4 * a)
        for j in range(1, 10):
            c = [prod(gamma + q * lam for q in range(n)) for n in range(j + 1)]
            kernel = [F((-1) ** r, c[r] * c[j - r]) for r in range(j + 1)]

            def operator(v):
                return [(gamma + r * lam) * v[r + 1] + (gamma + (j - 1 - r) * lam) * v[r]
                        for r in range(j)]

            assert not any(operator(kernel))
            for q in range(j):
                row = operator([r ** q for r in range(j + 1)])
                for _ in range(q):
                    row = [y - x for x, y in zip(row, row[1:])]
                assert set(row) == {factorial(q) * (2 * gamma + (j - 1 + q) * lam)}
    print("F.15-F.16 and F.28: p=1,2,3,7 and 1<=j<=9")
    for p, jmax in ((1, 4), (3, 3)):
        for j in range(1, jmax + 1):
            check_obstruction(j, p)
    print("F.8 vs F.17: exact ranks through degree 2j-1 for p=1,j=1..4 and p=3,j=1..3")


def threshold(h):
    if h < 3:
        return (0, 2, 5)[h]
    return max(6 * h - 3, 2 * h + 3 + (h - 1) ** 2 // 8)


def check_threshold():
    for h in range(3, 101):
        for d in range(-h, (h - 3) // 2 + 1):
            a, b = threshold(h) + d + 2, h - 2 * d
            for j in range(3, b + 1):
                assert a - 2 > 2 * (h + b - j) + j * (d + 1) - (j - 2)
    print("F.33 at S(h): 3<=h<=100, all allowed d and j>=3")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        check_characters()
        check_centers()
        check_threshold()
    elif len(sys.argv) == 3 and all(arg.isdecimal() for arg in sys.argv[1:]):
        s, h = map(int, sys.argv[1:])
        n, mu = 2 * s + h + 4, s + h
        char = character(s, h)
        print("N =", n, "mu =", mu, "h =", h, "s =", s, "S(h) =", threshold(h))
        print("dim(C_min), dim(C), dim(W) =", comb(mu + 3, h), comb(n + h, h), sum(char.values()))
        print("W = Z by F.4" if s >= threshold(h) else "Below the sufficient threshold of F.4")
        print("W spin multiplicities (L, copies)")
        for spin, copies in spin_mult(char).items():
            print(spin, copies)
    else:
        raise SystemExit("Usage: python -B count.py [s h]")
