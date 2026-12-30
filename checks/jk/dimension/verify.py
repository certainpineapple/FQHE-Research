"""Finite certificates for the two physical parameters,

Python 3 + NumPy, no floating point. See report.md for the degree bounds,
the all-shell argument and the map from electron readings to these rows.
"""
from itertools import combinations, combinations_with_replacement
from math import isqrt
import numpy as np

P = 65521


def pivots(t):
    """Greedy independent columns. Return their indices and signed determinant
    if t has full row rank. Columns are processed in the given order.
    """
    t = t.copy() % P
    p = []
    det = 1
    for j in range(t.shape[1]):
        i = len(p)
        x = np.flatnonzero(t[i:, j])
        if not len(x):
            continue
        k = i + x[0]
        if k != i:
            t[[k, i]] = t[[i, k]]
            det = -det
        val = int(t[i, j])
        det = det * val % P
        t[i] = t[i] * pow(val, -1, P) % P
        t[i+1:] = (t[i+1:] - t[i+1:, j, None] * t[i]) % P
        p.append(j)
        if i + 1 == len(t):
            break
    return p, det % P


def configs(k):
    if k == 3:
        return [(2, 3, 4), (1, 2, 4), (1, 2, 3)]
    if k == 6:
        return [(0, 1) + t for t in combinations(range(2, 10), 4)][1:10]
    assert k == 9
    return [(0, 1, 2, 3, 4) + t for t in combinations(range(5, 15), 4)][:16]


def blocks(k):
    """Each entry gives colors in column order and the polynomial multiplying
    this choice of boundary colors, in ascending powers of a.
    """
    if k == 3:
        yield (0, 1, 2), [1]
    first = (2, 1, 2, 0, 1, 2)
    if k == 6:
        yield first, [1]
    if k == 9:
        # R1 wedge R2 at shift 1, followed by R2 at shift 2.
        minors = [((0, 1), [-64, 8]), ((0, 2), [8]), ((1, 2), [-1])]
        for pair, w in minors:
            for t, r in enumerate(([64, -8], [-16, 2], [1])):
                yield first + pair + (t,), np.convolve(w, r)


def sign(x):
    return (-1) ** sum(i > j for i, j in combinations(x, 2))


def moment_indices(k):
    # upper bounds on i and i+2*j in a^i b^j
    return {3: (1, 3), 6: (3, 8), 9: (5, 13)}[k]


def degrees(k, e):
    # e-fold Minkowski sum of the proved support bound
    I, W = moment_indices(k)
    base = [(i, j) for i in range(I+1) for j in range((W-i)//2+1)]
    acc = {(0, 0)}
    for _ in range(e):
        acc = {(i+u, j+v) for i, j in acc for u, v in base}
    return sorted(acc)


def evaluate(points):
    """Parallel exact evaluation of all parameter coefficients at each point.
    Axis order in a moment is (point, exponent of a, exponent of b).
    """
    z = np.array(points, dtype=np.int64).T
    k, count = z.shape
    I, W = moment_indices(k)
    J = W // 2
    d = np.array([[[pow(int(x-y), -1, P) if i != j else 0
                    for x, y in zip(z[i], z[j])]
                   for j in range(k)] for i in range(k)], dtype=np.int64)
    S = d.sum(axis=1) % P
    d2 = d*d % P
    U = d2.sum(axis=1) % P
    d3 = d2*d % P
    d4 = d2*d2 % P
    # Ternary digit i of r is q_i. Only products by nonnegative powers
    # occur, so truncation outside this rectangle cannot feed back.
    M = np.zeros((3**k, count, I+1, J+1), dtype=np.int64)
    M[0, :, 0, 0] = 1

    def index(q):
        return sum(t * 3**i for i, t in enumerate(q))

    def shift(src, ii, jj):
        return src[:, :I+1-ii, :J+1-jj]

    for r in range(1, 3**k):
        i = next(j for j in range(k) if (r // (3**j)) % 3)
        l = r - 3**i
        u = l // 3**i % 3
        out = M[r]
        out[:] = M[l] * S[i, :, None, None]
        if u:
            out[:, 1:] -= shift(M[l-3**i], 1, 0) * U[i, :, None, None]
        for j in range(i+1, k):
            v = l // 3**j % 3
            if not v:
                continue
            t = l - 3**j
            out[:, :, 1:] += shift(M[t], 0, 1) * (v*d2[i, j, :, None, None])
            if u:
                out[:, 1:, 1:] -= shift(M[t-3**i], 1, 1) * (2*v*d3[i, j, :, None, None])
            if v == 2:
                t -= 3**j
                out[:, 1:, 1:] += shift(M[t], 1, 1) * (2*d3[i, j, :, None, None])
                if u:
                    out[:, 2:, 1:] -= shift(M[t-3**i], 2, 1) * (6*d4[i, j, :, None, None])
        out %= P

    result = np.zeros((count, I+1, J+1), dtype=np.int64)
    for row, f in blocks(k):
        v = np.zeros_like(result)
        for z0 in combinations(range(k), row.count(0)):
            for z1 in combinations([i for i in range(k) if i not in z0], row.count(1)):
                q = tuple(0 if i in z0 else 1 if i in z1 else 2 for i in range(k))
                c = np.full(count, sign(q)*sign(row), dtype=np.int64)
                for i, j in combinations(range(k), 2):
                    if q[i] == q[j]:
                        c = c * (z[j]-z[i]) % P
                if k == 3:
                    for i, t in enumerate(q):
                        c = c * z[i]**t % P
                if k == 9 and row[-1] not in row[-3:-1]:
                    c = c * sum(z[i] for i in range(k) if q[i] == row[-1]) % P
                v += M[index(q)] * c[:, None, None]
        v %= P
        for j, x in enumerate(f):
            result[:, j:] += x * shift(v, j, 0)
    result %= P
    for i in range(I+1):
        assert not np.any(result[:, i, (W-i)//2+1:])
    return result


def as_matrix(M, k, e):
    return np.stack([M[:, i, j] for i, j in degrees(k, e)], axis=1)


def symmetric_power(M, k, e):
    """Row alpha contains the coefficients of the product of readings alpha."""
    I, W = moment_indices(k)
    rows = list(combinations_with_replacement(range(len(M)), e))
    out = np.ones((len(rows), 1, 1), dtype=np.int64)
    for t in range(1, e+1):
        nxt = np.zeros((len(rows), t*I+1, t*W//2+1), dtype=np.int64)
        inds = [u[t-1] for u in rows]
        for i, j in degrees(k, 1):
            nxt[:, i:i+out.shape[1], j:j+out.shape[2]] += out * M[inds, i, j, None, None]
        out = nxt % P
    return as_matrix(out, k, e)


def tangent_tests(m, k):
    half = pow(2, -1, P)
    quarter = pow(4, -1, P)
    for name, a, b in [("JK4", half, 0), ("direct4", quarter, quarter),
                       ("Y1", 1, 1), ("infinity", 0, 0), ("Y2", half, half),
                       ("JK2_lift", 1, 0)]:
        t = []
        for i, j in degrees(k, 1):
            t.append([pow(a, i, P)*pow(b, j, P) % P,
                      i*pow(a, max(0, i-1), P)*pow(b, j, P) % P,
                      j*pow(a, i, P)*pow(b, max(0, j-1), P) % P])
        jet = m[[0, 4, 8]] @ t % P
        r, det = pivots(jet)
        assert len(r) == 3 and jet[0, 0]
        print(f"{name:10} first={jet[0, 0]:5} tangent_det={det:5}")


if __name__ == "__main__":
    assert all(P % i for i in range(2, isqrt(P)+1))
    print("prime", P)
    for k, e, size, target in [(6, 4, (495, 175), 51019), (9, 2, (136, 123), 19416)]:
        pts = configs(k)
        M = np.concatenate([evaluate(pts[t:t+8]) for t in range(0, len(pts), 8)])
        m = as_matrix(M, k, 1)
        h = symmetric_power(M, k, e)
        q, det = pivots(h.T)
        assert h.shape == size and len(q) == h.shape[1] and det == target
        print(f"k={k} linear={m.shape} power={e} matrix={size} rank={len(q)} det={det}")
        print("zero-based pivot indices", ",".join(map(str, q)))
        tangent_tests(m, k)
