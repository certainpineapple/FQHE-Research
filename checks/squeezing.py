"""Independent integer checks for A08.  Run python -B checks/squeezing.py.

Compare legal squeezes, prefix dominance, the full L+ equations and local
translation tests.  No projected CF state or analytic rank is used as input.
"""
from collections import defaultdict
from functools import cache
from itertools import accumulate, combinations
from fractions import Fraction
from math import gcd, lcm


if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def root(N, p):
    n = N//2
    N_phi = p*(N-1)+n-2
    inside = tuple(x for j in range(1, n-1)
                   for x in ((2*p+1)*j-1, (2*p+1)*j+p))
    return (0, p-1) + inside + (N_phi-p+1, N_phi)


def count(r, strict, squeezed):
    """Count without materializing Slaters, including the paper's N=16 test."""
    N, N_phi, total = len(r), r[-1], sum(r)
    bounds = tuple(accumulate(r))

    @cache
    def rec(low, k, d):
        if k == 0:
            return int(d == 0)
        gaps = strict*k*(k-1)//2
        if not k*low+gaps <= d <= k*N_phi-gaps:
            return 0
        if squeezed:
            low = max(low, bounds[N-k] - (total-d))
        return sum(rec(x+strict, k-1, d-x)
                   for x in range(low, (d-gaps)//k+1))

    return rec(0, N, total)


def sector(N, N_phi, strict, d, low=0):
    if N == 0:
        if d == 0:
            yield ()
        return
    gaps = strict*N*(N-1)//2
    if low*N+gaps <= d <= N*N_phi-gaps:
        for x in range(low, (d-gaps)//N+1):
            for tail in sector(N-1, N_phi, strict, d-x, x+strict):
                yield (x,) + tail


def descendants(r, strict, unit):
    """Search the occupation graph, with and without limiting each move to t=1."""
    seen, queue = {r}, [r]
    while queue:
        a = queue.pop()
        for i, j in combinations(range(len(r)), 2):
            for t in range(1, (a[j]-a[i]-strict)//2+1):
                b = list(a)
                b[i] += t
                b[j] -= t
                b = tuple(sorted(b))
                if (not strict or len(set(b)) == len(r)) and b not in seen:
                    seen.add(b)
                    queue.append(b)
                if unit:
                    break
    return seen


def derivative(a, strict):
    """Monomial orbit sums or unnormalized Slaters, with target multiplicity."""
    for i, x in enumerate(a):
        if not x or (i and a[i-1] == x):
            continue
        if strict and i and a[i-1] == x-1:
            continue
        b = a[:i] + (x-1,) + a[i+1:]
        yield b, x*b.count(x-1)


def raising(columns, strict):
    rows = defaultdict(dict)
    for j, a in enumerate(columns):
        for b, coeff in derivative(a, strict):
            rows[b][j] = coeff
    return list(rows.values())


@cache
def translated(a, strict, target):
    """Degree target of the local orbit sum at z_i+t; suppress the t power."""
    if sum(a) <= target:
        return {a: 1}
    result = defaultdict(int)
    for b, x in derivative(a, strict):
        for c, y in translated(b, strict, target).items():
            result[c] += x*y
    step = sum(a)-target
    assert all(v % step == 0 for v in result.values())
    return {c: v//step for c, v in result.items()}


def local(columns, p):
    """All central-sector clustering equations. No HW, root, or pairing input.

    With exterior orbitals fixed the interior degree s is fixed. Impose degree
    min(s,c-1) of exp(t sum d_i) on the interior. Every lower degree follows
    by further differentiation. Exchange symmetry takes care of other subsets.
    """
    N, strict = len(columns[0]), p % 2 == 0
    for k, c in enumerate((p-1, 3*p-1, 6*p, 10*p+1), 2):
        if k > N or c <= strict*k*(k-1)//2:
            continue
        rows = defaultdict(dict)
        splits = [(I, tuple(i for i in range(N) if i not in I),
                   (-1)**(strict*(sum(I)-k*(k-1)//2)))
                  for I in combinations(range(N), k)]
        for j, a in enumerate(columns):
            used = set()
            for I, J, sign in splits:
                inside = tuple(a[i] for i in I)
                if inside in used:
                    continue
                used.add(inside)
                outside = tuple(a[i] for i in J)
                for b, v in translated(inside, strict, c-1).items():
                    rows[outside, b][j] = sign*v
        for key in sorted(rows, key=lambda pair: -sum(pair[0])):
            yield rows[key]
        translated.cache_clear()


def pivots_of(rows, limit=None):
    """Exact row reduction over Q with primitive integer representatives."""
    pivots = {}
    for source in rows:
        row = source.copy()
        while row:
            j = max(row)
            if j not in pivots:
                pivots[j] = row
                if len(pivots) == limit:
                    return pivots
                break
            # Keep the shorter of two rows at the same leading position.
            old = pivots[j]
            if len(row) < len(old):
                old, pivots[j], row = row, row, old.copy()
            a, b = old[j], row[j]
            if len(old) == 1:
                del row[j]
                continue
            g = gcd(a, b)
            a, b = a//g, b//g
            if a != 1:
                row = {k: a*v for k, v in row.items()}
            for k, v in old.items():
                y = row.get(k, 0)-b*v
                if y:
                    row[k] = y
                else:
                    row.pop(k, None)
            if a != 1 and row:
                g = gcd(*row.values())
                if g > 1:
                    row = {k: v//g for k, v in row.items()}
    return pivots


def kernel_vectors(size, pivots):
    vectors = []
    for i in range(size):
        if i not in pivots:
            v = [0]*size
            v[i] = 1
            for j, eq in sorted(pivots.items()):
                v[j] = -sum(c*v[k] for k, c in eq.items())/Fraction(eq[j])
            scale = lcm(*(x.denominator for x in v))
            vec = [int(x*scale) for x in v]
            vectors.append(vec)
    return vectors


def apply(row, vector):
    return sum(x*vector[j] for j, x in row.items())


def nullity(size, eqs, lower):
    """Once few unknowns remain, continue on an exact integer kernel basis."""
    rows = iter(eqs)
    cutoff = 30
    assert 0 <= lower < size
    if size <= 2*cutoff:
        return size-len(pivots_of(rows, size-lower))
    initial = pivots_of(rows, size-cutoff)
    vectors = kernel_vectors(size, initial)
    # Keep unprocessed rows from the same iterator and apply them to this basis.
    residual = ({j: y for j, v in enumerate(vectors) if (y := apply(row, v))}
                for row in rows)
    return len(vectors)-len(pivots_of(residual, len(vectors)-lower))


def check(N, p):
    strict, r = p % 2 == 0, root(N, p)
    N_phi = r[-1]
    assert 2*sum(r) == N*N_phi
    full = list(sector(N, N_phi, strict, sum(r)))
    allowed = descendants(r, strict, unit=False)
    assert allowed == descendants(r, strict, unit=True)
    assert allowed == {a for a in full if all(x >= y for x, y in
                       zip(accumulate(a), accumulate(r)))}
    assert (len(full), len(allowed)) == (count(r, strict, False), count(r, strict, True))
    selected = sorted(allowed)
    hw = raising(selected, strict)
    singlets = kernel_vectors(len(selected), pivots_of(sorted(hw, key=len)))
    assert all(apply(row, v) == 0 for v in singlets for row in hw)
    d = len(singlets)
    assert any(v[selected.index(r)] for v in singlets)
    # Verify S inside the unrestricted kernel on each rational null vector.
    positions = {a: i for i, a in enumerate(selected)}
    contacts = list(local(full, p))
    for v in singlets:
        w = [v[positions[a]] if a in positions else 0 for a in full]
        assert all(apply(row, w) == 0 for row in contacts)
    # Independent equations give a matching upper bound. Extra rows then
    # cannot lower the nullity, since the vectors satisfy every equation.
    dim_k = nullity(len(full), contacts, d)
    one = list(sector(N, N_phi, strict, sum(r)-1))
    extra = nullity(len(one), local(one, p), 0)
    print(p, N, N_phi, len(full), len(selected), d, dim_k, extra, flush=True)
    assert dim_k == d == (N+2)//4 and extra == 0


if __name__ == "__main__":
    print("p N N_phi full squeezed dim_S dim_K0 dim_K1")
    for p in (1, 2, 3, 4):
        for N in ((4, 6, 8) if p <= 2 else (4,)):
            check(N, p)
    print("p N N_phi full squeezed")
    for N in (10, 12, 14, 16):
        r = root(N, 2)
        totals = count(r, True, False), count(r, True, True)
        print(2, N, r[-1], *totals)
    assert totals == (155484150, 99608768)
