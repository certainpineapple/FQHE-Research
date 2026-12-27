"""Independent exact sphere/tangent-plane checks for six 12-particle columns.

Starting only with the labelled matching expansion, evaluate three double-pair
limits inside the six-particle contact. This uses no precomputed contact table,
row pencil or output basis. All arithmetic is rational. Python 3.10+.
"""
from itertools import combinations
from fractions import Fraction as Q
from functools import lru_cache
from math import prod



def samples(rows, rho, spectator, x, y):
    # Coordinates (0,0,2,2,x,y) are the coefficients of epsilon for the
    # interior six particles. The outer six are fixed at spectator.
    u = (0, 0, 2, 2, x, y) + spectator
    vals = [Q(0)] * 4  # values at t=0,1,2,3
    for I in combinations(range(12), rows):
        B = [int(i in I) for i in range(12)]
        g = sum(B[:6])
        if g not in (3, 4) or not (B[0] or B[1]) or not (B[2] or B[3]):
            continue
        fac = 1
        for i, j in combinations(range(12), 2):
            if (i, j) in ((0, 1), (2, 3)):
                # A mixed pair contributes +1 including its internal sign.
                # Two derivative columns give delta+rho^2-(1-rho)^2.
                continue
            diff = u[j] if i < 6 <= j else u[j] - u[i]
            fac *= (-1 if B[i] > B[j] else 1) * diff ** (1 + (B[i] == B[j]))
        leftover = tuple(i for i in I if i >= 4)
        singles = {}
        for i in leftover:
            singles[i] = sum(
                Q(1 - rho * B[j], u[i] if j < 6 <= i else u[i] - u[j])
                for j in range(6 if i < 6 else 12) if i != j
            )
        # Matchings that cross the cluster boundary have higher order.
        @lru_cache(None)
        def matches(indices, t):
            if not indices:
                return 1
            i = indices[0]
            res = singles[i] * matches(indices[1:], t)
            for k, j in enumerate(indices[1:], 1):
                if i < 6 <= j:
                    continue
                rem = indices[1:k] + indices[k + 1:]
                res += Q(t - 3 + rho**2, (u[i] - u[j])**2) * matches(rem, t)
            return res
        for t in range(4):
            vals[t] += fac * (t + 2*rho - 4)**(sum(B[:4])-2) * matches(leftover, t)

    den = (2**6 * (x*(x-2)*y*(y-2))**2 *
           prod(b-a for a,b in combinations(spectator, 2)) *
           prod(a**6 for a in spectator))
    return [Q(v, den) for v in vals]


def inverse(matrix):
    """Exact Gauss-Jordan inversion."""
    n = len(matrix)
    aug = [[Q(x) for x in row] + [Q(i == j) for j in range(n)]
           for i, row in enumerate(matrix)]
    for i in range(n):
        p = next(j for j in range(i, n) if aug[j][i])
        aug[i], aug[p] = aug[p], aug[i]
        aug[i] = [x / aug[i][i] for x in aug[i]]
        for j in range(n):
            if i != j:
                aug[j] = [x - aug[j][i] * y for x, y in zip(aug[j], aug[i])]
    return [row[n:] for row in aug]


def mul(A, B):
    return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]


def determinant(E):
    """Laplace expansion in a polynomial ring over the rationals.

    An entry is the coefficient triple for a linear form in x, y, z.
    A polynomial is a dictionary keyed by three nonnegative exponents.
    """
    @lru_cache(None)
    def minor(cols):
        if not cols:
            return {(0,0,0): Q(1)}
        i = len(E) - len(cols)
        out = {}
        for h, col in enumerate(cols):
            sub = minor(cols[:h] + cols[h+1:])
            for j, value in enumerate(E[i][col]):
                if not value:
                    continue
                for powers, coefficient in sub.items():
                    inc = list(powers)
                    inc[j] += 1
                    key = tuple(inc)
                    out[key] = out.get(key, Q(0)) + (-1)**h * value * coefficient
        return {k:v for k,v in out.items() if v}
    return minor(tuple(range(len(E))))


def check():
    points = [(1, 3), (1, 5), (3, 4)]
    # For (w,v)=(0,2) the left interpolation matrix reads off a,b,c.
    eval_abc = [[4*(x-y)**2, (x-y)**2*(x-1)*(y-1), x*(x-2)*y*(y-2)]
                for x,y in points]
    read = mul([[-8,2,0],[12,-1,0],[0,0,1]], inverse(eval_abc))
    eval_t = [[t**j for t in range(4)] for j in range(4)]
    mat = []
    for r in [6,7,9,11,18,24]:
        spectator = (1,2,3,4,5,r)
        out = []
        for b,rho,idx in [(7,Q(11,6),[0,2,3]), (6,Q(2),[1,2,3])]:
            cloud = [samples(b, rho, spectator, x, y) for x,y in points]
            coeff = mul(mul(read, cloud), inverse(eval_t))
            out.extend(tuple(row[j] for row in coeff) for j in idx)
        mat.append(out)
    det = determinant(mat)
    # Coefficient of x^3 z^3. Only here are expected values first used.
    scalar = det[3,0,3]
    expected = -Q(2**70 * 3**28 * 5**16 * 7 * 11**4 * 43 * 53 *
                  1637 * 13780858444963, 19 * 23)
    if scalar != expected:
        raise ValueError("incorrect scalar", scalar)
    coeff = {k:v/scalar for k,v in det.items()}
    if coeff != {(3,0,3):1, (2,1,3):Q(-3,2), (2,2,2):-2,
                 (1,3,2):3, (1,4,1):1, (0,5,1):Q(-3,2)}:
        raise ValueError("incorrect polynomial", coeff)
    print("scalar:", scalar)
    prime = 1000003
    print("scalar mod", prime, scalar.numerator*pow(scalar.denominator,-1,prime)%prime)
    for powers, value in sorted(coeff.items(), reverse=True):
        print(powers, value)
    print("Exact determinant verified.")


if __name__ == "__main__":
    check()
