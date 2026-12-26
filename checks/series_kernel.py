"""Exact local-parent zero-mode counts for small shells, uniform in integer p>=1.

Run python -B checks/series_kernel.py (or append a list of sizes, e.g. 7 8).
The largest size is slower. The only common input to these calculations and
the analytic pairing argument is the clustering bound of I, Eqs. (14)-(15).
There is no assumed CF span, pairing interpolation, or numerical rank tolerance.
"""
from collections import defaultdict
from heapq import heapify, heappop, heappush
from itertools import combinations, combinations_with_replacement
from math import gcd
import sys

import sympy as s
from sympy.polys.matrices import DomainMatrix

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def columns(N, degree_cap):
    """Monomial symmetric functions of the quotient by Delta^(p-1).

    degree_cap is the degree cap of the quotient. A term has the same coefficient
    on every permutation. All constraints are at the origin, followed by
    total translation invariance. The bounds for k>=6 are redundant.
    """
    lower = (2, 6, 11, 18, 26, 36, 47)
    result = defaultdict(list)
    for a in combinations_with_replacement(range(degree_cap+1), N):
        if 2*sum(a) <= N*degree_cap and all(sum(a[:k]) >= d
                                  for k, d in enumerate(lower, 3) if k <= N):
            result[sum(a)].append(a)
    return result


def translation(columns):
    rows = defaultdict(dict)
    for j, col in enumerate(columns):
        for x in set(col):
            if not x:
                continue
            a = list(col)
            a[a.index(x)] -= 1
            # Each target entry x-1 can have come from an entry x.
            rows[tuple(a)][j] = x*a.count(x-1)
    return list(rows.values())


def eliminate(rows, size):
    """Sparse integer elimination. Prefer short rows, then sparse columns."""
    cols = [set() for _ in range(size)]
    priority = []
    for i, row in enumerate(rows):
        for j in row:
            cols[j].add(i)
        priority.append((len(row), i))
    heapify(priority)
    pivots = []
    while priority:
        n, i = heappop(priority)
        row = rows[i]
        if n != len(row):
            continue
        lead = min(row, key=lambda j: (len(cols[j]), -j))
        pivots.append((lead, row))
        rows[i] = {}
        for j in row:
            cols[j].remove(i)
        for t in list(cols[lead]):
            other = rows[t]
            a, b = row[lead], other[lead]
            if n == 1:
                del other[lead]
            else:
                if a != 1:
                    other = rows[t] = {j: x*a for j, x in other.items()}
                for j, x in row.items():
                    if j not in other:
                        cols[j].add(t)
                        other[j] = -b*x
                    else:
                        other[j] -= b*x
                        if not other[j]:
                            del other[j]
                            cols[j].remove(t)
                g = gcd(*other.values())
                if g > 1:
                    rows[t] = {j: x//g for j, x in other.items()}
            if other:
                heappush(priority, (len(other), t))
        cols[lead].clear()
    assert all(not row for row in rows)
    return pivots


def highest(columns):
    pivots = eliminate(translation(columns), len(columns))
    leading = {i for i, row in pivots}
    free = [i for i in range(len(columns)) if i not in leading]
    assert len(leading) == len(pivots)
    vectors = [s.zeros(1, len(free)) for _ in columns]
    for j, i in enumerate(free):
        vectors[i][j] = 1
    for lead, row in reversed(pivots):
        total = s.zeros(1, len(free))
        for j, x in row.items():
            if j != lead:
                total += x*vectors[j]
        vectors[lead] = -total/row[lead]
    # Verify the basis on the original equations, before imposing the contact.
    for row in translation(columns):
        assert sum((x*vectors[j] for j, x in row.items()),
                   s.zeros(1, len(free))).is_zero_matrix
    return len(free), dict(zip(columns, vectors))


def uniform_rank(M, p):
    """Generic rank over Q(p), then certify no rank drops at positive integers."""
    rank = DomainMatrix.from_Matrix(M).rank()
    if not rank:
        return 0
    g = s.Poly(0, p, domain='QQ')
    for a in combinations(range(M.rows), rank):
        for b in combinations(range(M.cols), rank):
            g = g.gcd(s.Poly(M.extract(a, b).det(), p, domain='QQ'))
            if g and not any(t.is_integer and t > 0 for t in g.ground_roots()):
                print("    nonzero minor certificate:", s.factor(g.as_expr()), flush=True)
                return rank
    raise AssertionError((M, g))


def six(N, degree_cap, degree, dim, basis):
    """Direct ordered coefficients of Eq. (16) of I for each spectator term."""
    if N < 6 or dim == 0:
        return dim
    p = s.Symbol('p')
    h = p-1
    rows = []
    for rest in combinations_with_replacement(range(degree_cap+1), N-6):
        if sum(rest) != degree-18:
            continue

        def get(i, j):
            a = tuple(sorted((0, 0, 2+i, 4-i, 5+j, 7-j)+rest))
            return basis.get(a, s.zeros(1, dim))

        # All cross-pair powers go to later indices by saturation of both
        # prefix bounds. In each pair only 1 and -(p-1) can contribute.
        a00 = get(0, 0)
        a01 = get(0, 1)-h*a00
        a11 = get(1, 1)-h*(get(0, 1)+get(1, 0))+h*h*a00
        y = (3*p+1)**2*a11+(9*p**3+43*p**2+19*p+1)*a01-4*h*h*(2*p+1)*a00
        rows.append(y.applyfunc(s.expand))
    return dim-uniform_rank(s.Matrix.vstack(*rows), p) if rows else dim


# N, residual flux, multiplicities (before, after) in descending order of 2L.
CASES = [
    (4, 4, [(2, 2), (0, 0), (1, 1)]),
    (5, 5, [(1, 1), (1, 1)]),
    (6, 6, [(2, 1)]),
    (6, 7, [(3, 2), (1, 1), (3, 3), (0, 0)]),
    (7, 8, [(2, 1), (1, 1), (2, 2)]),
    (8, 9, [(2, 1)]),
    (8, 10, [(4, 2), (2, 1), (6, 5), (2, 2), (4, 4)]),
    (9, 11, [(2, 1), (3, 1), (2, 1)]),
]


def run(N, degree_cap, expected):
    counts = {}
    for degree, col in sorted(columns(N, degree_cap).items()):
        spin = N*degree_cap-2*degree
        dim, basis = highest(col)
        value = six(N, degree_cap, degree, dim, basis)
        counts[spin] = (dim, value)
        print(f"N={N} cap={degree_cap} 2L={spin} columns={len(col)} "
              f"before={dim} after={value}", flush=True)
    assert list(counts.values()) == expected
    assert list(counts) == list(range(N*degree_cap % 2, 2*len(expected), 2))[::-1]
    print("    total:", sum((l+1)*y for l, (x, y) in counts.items()), flush=True)


if __name__ == "__main__":
    sizes = {int(x) for x in sys.argv[1:]} or {n for n, _, _ in CASES}
    assert sizes <= {n for n, _, _ in CASES}
    for n, cap, expected in CASES:
        if n in sizes:
            run(n, cap, expected)
