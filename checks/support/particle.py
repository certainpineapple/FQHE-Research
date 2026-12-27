"""Finite cross-checks for Paper III, F04. Run with Python 3.10+, NumPy and SymPy.

The diagonal colour blocks use integer samples reduced modulo a prime. A full
row rank certifies a nonzero minor over C. No floating-point rank decisions.
The pair and triple tests compute only the retained-side projected image.
"""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement as multisets, permutations
from math import comb, prod
import numpy as np
import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

PRIME = 1_000_003
assert sp.isprime(PRIME)


def rank_mod(matrix):
    data = np.asarray(matrix, dtype=np.int64).copy() % PRIME
    rank = 0
    for col in range(data.shape[1]):
        pivot = np.flatnonzero(data[rank:, col])
        if not len(pivot):
            continue
        data[[rank, rank+pivot[0]]] = data[[rank+pivot[0], rank]]
        row = data[rank] * pow(int(data[rank, col]), -1, PRIME) % PRIME
        tail = data[rank+1:]
        tail[:] = (tail - tail[:, col, None]*row) % PRIME
        rank += 1
        if rank == data.shape[0]:
            break
    return rank


def check_lowest_occupation(h, s):
    # Direct determinant with columns (f,zf) for the filled Lambda_0.
    # In the smallest first-colour sector, the second-colour Vandermonde
    # starts with 1 and continues with z, ..., z^(L-1).
    L = s+h+2
    forced = L-h
    N = 2*L-h
    H = lambda x: (x+2)**h
    vandermonde = lambda roots: prod(j-i for i, j in combinations(roots, 2))
    for first in [forced-1, forced]:
        X = range(1, first+1)
        Y = range(first+1, N+1)
        rows = [[x**j for j in range(L-1)] + [0] +
                [x**j*H(x) for j in range(forced)] for x in X]
        rows += [[y**(j+1) for j in range(L-1)] + [1] + [0]*forced for y in Y]
        det = sp.Matrix(rows).det(method="domain-ge")
        if first < forced:
            assert det == 0
        else:
            assert abs(det) == vandermonde(X)*vandermonde(Y)*prod(map(H, X))


def multiply(A, B):
    # Independent polynomial products in the columns, ascending coefficients.
    C = np.zeros((len(A)+len(B)-1, A.shape[1]), dtype=np.int64)
    for i, x in enumerate(A):
        C[i:i+len(B)] = (C[i:i+len(B)] + x*B) % PRIME
    return C


def colour_block(a, b, p, h, s):
    k = a+b
    d, e = s+2-a, s+h+2-b
    D, E = p*(d+e)+d+h, p*(d+e)+e
    # Ordered roots of each colour contribute symmetric powers. The samples
    # below vary polynomials of exterior roots and H. Scaling the argument in
    # all three by a common scalar isolates each total degree by interpolation.
    weights = defaultdict(list)
    for i in multisets(range(D+1), a):
        for j in multisets(range(E+1), b):
            weights[sum(i)+sum(j)].append((i, j))
    count = max(map(len, weights.values())) + 8
    rng = np.random.default_rng([4204, p, h, s, a, b])
    A, B, H = [rng.integers(PRIME, size=(m+1, count), dtype=np.int64)
               for m in (d, e, h)]
    R = multiply(A, B)
    U, V = multiply(A, H), B
    for _ in range(p):
        U, V = multiply(U, R), multiply(V, R)
    assert (len(U), len(V)) == (D+1, E+1)
    total = 0
    for indices in weights.values():
        samples = np.ones((len(indices), count), dtype=np.int64)
        for row, (i, j) in zip(samples, indices):
            for q in i:
                row[:] = row*U[q] % PRIME
            for q in j:
                row[:] = row*V[q] % PRIME
        rank = rank_mod(samples)
        assert rank == len(indices)
        total += rank
    assert total == comb(D+a, a)*comb(E+b, b)
    return total


def projected_pair(p, N_phi):
    # Columns are ordered z_1^i z_2^j. For each pair of spinor components
    # act with (N_phi+1)u-zu'+v' on their product with (z_2-z_1)^p.
    mu2 = N_phi-p
    orbitals = [(colour, i) for colour in range(2) for i in range(mu2+2)]
    by_weight = defaultdict(list)
    for left, right in combinations(orbitals, 2):
        weight = p + sum(i-colour for colour, i in (left, right))
        row = [0]*(N_phi+1)
        for sign, (c, i), (d, j) in [(1, left, right), (-1, right, left)]:
            for q in range(p+1):
                a, b = q+i, p-q+j
                coeff = sign*(-1)**q*comb(p, q)
                coeff *= (a if c else N_phi+1-a)*(b if d else N_phi+1-b)
                if coeff:
                    assert 0 <= a-c <= N_phi and 0 <= b-d <= N_phi
                    row[a-c] += coeff
        if any(row):
            by_weight[weight].append(row)
    total = sum(rank_mod(rows) for rows in by_weight.values())
    # The universal factor Delta^(p-1) leaves a symmetric polynomial
    # of individual degree at most N_phi-p+1, an independent upper bound.
    assert total == comb(N_phi-p+3, 2)
    return total


def projected_triple(N_phi):
    # p=1. Expand both the Slater determinant and the degree-three
    # Vandermonde as permutation sums. Keep one ordered exponent triple
    # per symmetric monomial, with no multiplicity factor.
    orbitals = [(colour, i) for colour in range(2) for i in range(N_phi)]
    signed = [(perm, (-1)**sum(i > j for i, j in combinations(perm, 2)))
              for perm in permutations(range(3))]
    columns, rows = defaultdict(dict), defaultdict(list)
    for key in multisets(range(N_phi+1), 3):
        index = columns[sum(key)]
        index[key] = len(index)
    for orbit in combinations(orbitals, 3):
        weight = 3+sum(i-c for c, i in orbit)
        index = columns[weight]
        row = [0]*len(index)
        for order, s1 in signed:
            (c, i), (d, j), (e, k) = (orbit[a] for a in order)
            for (u, v, w), s2 in signed:
                x, y, z = i+u, j+v, k+w
                key = (x-c, y-d, z-e)
                if key[0] <= key[1] <= key[2]:
                    coeff = s1*s2*(x if c else N_phi+1-x)*(y if d else N_phi+1-y)
                    coeff *= (z if e else N_phi+1-z)
                    if coeff:
                        row[index[key]] += coeff
        if any(row):
            rows[weight].append(row)
    total = sum(rank_mod(block) for block in rows.values())
    # The symmetric polynomial vanishes on the full triple diagonal.
    # Restricting arbitrary symmetric functions there has rank 3F+1.
    assert total == comb(N_phi+3, 3) - (3*N_phi+1)
    return total


def main():
    for p, h, k in [(1, 0, 2), (1, 1, 2), (2, 1, 2), (2, 2, 2),
                    (3, 3, 2), (1, 1, 3)]:
        s = (p+1)*k
        N, mu = 2*s+h+4, s+h
        N_phi = p*(N-1)+mu
        check_lowest_occupation(h, s)
        blocks = [colour_block(a, k-a, p, h, s) for a in range(k+1)]
        assert sum(blocks) == comb(2*(N_phi-p*(k-1))+4, k)
        msg = f"p={p} h={h} N={N} N_phi={N_phi} k={k} colours={blocks} total={sum(blocks)}"
        if k == 2:
            msg += f" projected_pair={projected_pair(p, N_phi)}"
        elif k == 3 and p == 1:
            msg += f" projected_triple={projected_triple(N_phi)}"
        print(msg, flush=True)


if __name__ == "__main__":
    main()
