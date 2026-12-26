"""Integer checks of the graph basis and its signed restriction, Paper I A08.

Run python -B checks/squeezing_graph.py. No projected states are used.
The symmetrization is a sum over (2n)! permutations, without averaging.
"""
from functools import cache
from itertools import combinations, permutations
from math import comb, factorial, prod


if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def weights(n, h):
    """Return every edge, including the zeros, in A-then-B vertex order."""
    # A = [a0, x1,u1, ..., xh,uh, c1,...,cr], B = [b0,v1,...,vh,b1,...,bh,d1,...,dr]
    assert 0 <= 2*h <= n-1
    cross = [[1]*n for _ in range(n)]
    for j in range(h+1):
        cross[0][j] = 0
    for j in range(1, h+1):
        cross[0][h+j] = 2
        cross[2*j-1][h+j] = cross[2*j][h+j] = 0
    for j in range(2*h+1, n):
        cross[j][j] = 0
    assert all(sum(row) == n-1 for row in cross)
    assert all(sum(col) == n-1 for col in zip(*cross))
    return [(i, j, 2 if j < n or i >= n else cross[i][j-n])
            for i, j in combinations(range(2*n), 2)]


def check_subsets(n, edges):
    """Compare every induced edge sum to the bosonic root, endpoints included."""
    N_phi = 3*n-3
    root = (0, 0) + tuple(x for j in range(1, n-1) for x in (3*j-1, 3*j+1)) + (N_phi, N_phi)
    for size in range(1, 2*n+1):
        target = sum(root[:size])
        for subset in combinations(range(2*n), size):
            chosen = set(subset)
            x = sum(i < n for i in chosen)
            y = size-x
            wt = sum(m for i, j, m in edges if i in chosen and j in chosen)
            assert wt >= 2*comb(x, 2)+2*comb(y, 2)+x*y-max(x, y)
            assert wt >= target


def delta(a):
    return prod(y-x for x, y in combinations(a, 2))


def formula(n, h, w, z):
    k, r = n-h, n-2*h-1
    coeff = (-1)**comb(r+1, 2) * 2**n * factorial(h+1)**2 * factorial(r)
    common = delta(w)**6 * delta(z)**2 * prod((a-b)**2 for a in w for b in z)
    residual = sum(delta([w[i] for i in J])**2 *
                   prod((a-b) for i, a in enumerate(w) if i not in J for b in z)
                   for J in combinations(range(k), h+1))
    return coeff * common * residual


def matchings(edges, k):
    zero = [(i, j) for i, j, m in edges if m == 0]
    return [pairs for pairs in combinations(zero, k)
            if len({i for pair in pairs for i in pair}) == 2*k]


def direct(n, h, edges, w, z):
    """Evaluate the defining symmetrized polynomial at repeated arguments."""
    k = n-h
    pairs = matchings(edges, k)
    assert not matchings(edges, k+1) and len(pairs) == 2**h*(h+1)
    powers = [(i, j) for i, j, m in edges for _ in range(m)]
    if n <= 4:
        # Even the permutations of identical arguments must all be counted.
        full = z+tuple(x for a in w for x in (a, a))
        return sum(prod(X[i]-X[j] for i, j in powers) for X in permutations(full))
    # Skip only terms killed by a positive edge and account for the 2^k
    # swaps at equal arguments. No residue or cancellation formula is used.
    total = 0
    for matching in pairs:
        left = sorted(set(range(2*n)) - {i for ij in matching for i in ij})
        X = [0]*(2*n)
        for centers in permutations(w):
            for (i, j), a in zip(matching, centers):
                X[i] = X[j] = a
            for singles in permutations(z):
                for i, a in zip(left, singles):
                    X[i] = a
                total += prod(X[i]-X[j] for i, j in powers)
    return 2**k * total


def root_coefficient(n, h):
    """Sum signs of *all* orders meeting the prefix equalities.

    This recursion does not discard or pair the canceling permutations.
    The subset already used determines the incoming weight at each step.
    """
    N_phi = 3*n-3
    target = (0, 0) + tuple(x for j in range(1, n-1)
                            for x in (3*j-1, 3*j+1)) + (N_phi, N_phi)
    adjacency = [[0]*(2*n) for _ in target]
    for i, j, weight in weights(n, h):
        adjacency[i][j] = adjacency[j][i] = weight

    @cache
    def fill(mask):
        position = mask.bit_count()
        if position == 2*n:
            return 1, 1
        signed = total = 0
        for i, row in enumerate(adjacency):
            if mask & (1 << i):
                continue
            degree = sum(x for j, x in enumerate(row) if mask & (1 << j))
            if degree == target[position]:
                value, ways = fill(mask | (1 << i))
                signed += (-1 if i >= n and degree % 2 else 1)*value
                total += ways
        return signed, total

    return fill(0)


if __name__ == "__main__":
    print("N h k subsets signed-restriction")
    for n in range(2, 8):
        for h in range((n+1)//2):
            k = n-h
            edges = weights(n, h)
            check_subsets(n, edges)
            w = tuple(10+j*j for j in range(k))
            z = tuple(-j**2 for j in range(2*h))
            assert direct(n, h, edges, w, z) == formula(n, h, w, z) != 0
            print(2*n, h, k, 2**(2*n)-1, "OK", flush=True)
    print("N root coefficients by h")
    for n in range(2, 11):
        coefficients = []
        for h in range((n+1)//2):
            actual, ways = root_coefficient(n, h)
            expected = 0
            if n == 2:
                expected = -8
            elif h == 1:
                expected = 32*(-1)**comb(n-3, 2)*factorial(n-3)
            assert actual == expected
            if h >= 2:
                assert ways > 0  # A real cancellation, not an empty sum.
            coefficients.append(actual)
        print(2*n, coefficients, flush=True)
