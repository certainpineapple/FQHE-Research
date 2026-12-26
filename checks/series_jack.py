"""Uniform two-hole certificates for N=10,12,14. Uses Python 3.12 and SymPy.

The compressed files store integers at selected free coordinates. Recompute
the remaining coordinates by triangular equations and verify ALL translation
equations, independence, and a polynomial rank bound. Generation of the
witnesses is unnecessary. Run with assertions enabled, e.g. from repo root:
python -B checks/series_jack.py
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
import json
import lzma
from math import gcd, lcm
from pathlib import Path
import sympy as s
from sympy.polys.matrices import DomainMatrix

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

CASES = {
    # N, L : (number of columns, independent vectors, generic rank, survivors)
    (10, 1): (690, 9, 2, 7), (10, 2): (636, 7, 3, 4),
    (12, 0): (4886, 9, 3, 6), (12, 1): (4787, 7, 4, 3),
    (12, 2): (4597, 18, 11, 7), (14, 1): (35407, 22, 16, 6)
}


def low(j):
    n, r = divmod(j, 2)
    t = max(0, 3*n*n-1) if r else 3*n*(n-1)
    return j*(j-1)//2+t


def roots(N, L):
    # Fermionized indices a_i = lambda_i+i, increasing, i starts at zero.
    a_max = 5*N//2-3
    D = N*a_max//2-L
    bound = [max(low(i), D-(N-i)*a_max+low(N-i)) for i in range(N+1)]
    hi = [a_max-4*(j//2)-j % 2 for j in reversed(range(N))]

    def extend(a, total):
        i = len(a)
        if i == N:
            if total == D:
                yield a
            return
        lower = max(a[-1]+1 if i else 0, a[-2]+4 if i >= 2 else 0,
                    bound[i+1]-total, D-total-sum(hi[i+1:]))
        left = N-i
        upper = min(hi[i], (D-total-sum(4*(j//2)+j % 2 for j in range(left)))//left)
        for x in range(lower, upper+1):
            yield from extend(a+(x,), total+x)
    return list(extend((), 0))


def translation(B):
    rows = defaultdict(dict)
    for c, a in enumerate(B):
        for i, x in enumerate(a):
            if not x or (i and x-a[i-1] < 2) or (i >= 2 and x-a[i-2] <= 4):
                continue
            w = Fraction(3*x-4*i, 3)
            for j in range(i):
                q = 3*(x-a[j])-4*(i-j)
                w *= Fraction((q+1)*(q-4), q*(q-3))
            if w:
                rows[a[:i]+(x-1,)+a[i+1:]][c] = w
    out = []
    for row in rows.values():
        den = lcm(*(v.denominator for v in row.values()))
        vals = {i: int(x*den) for i, x in row.items()}
        out.append(primitive(vals))
    return out


def primitive(row):
    d = gcd(*row.values())
    return {i: v//d for i, v in row.items()} if d > 1 else row


def pivots(rows):
    # Compression only. Omitting a pivot simply stores more coordinates.
    prev = {}
    for row in rows:
        v = row
        while v:
            j = max(v)
            if j not in prev:
                prev[j] = v
                break
            w = prev[j]
            if len(v)+len(w) > 36:
                break
            d = gcd(v[j], w[j])
            a, b = w[j]//d, v[j]//d
            z = {i: x*a for i, x in v.items()}
            for i, x in w.items():
                y = z.get(i, 0)-b*x
                if y:
                    z[i] = y
                else:
                    z.pop(i, None)
            v = primitive(z)
            if any(abs(x).bit_length() > 310 for x in v.values()):
                break
    return prev


def path(N, L):
    return Path(__file__).with_name("series_data")/f"N{N}_L{L}.json.xz"


def recover(N, L, rows, size, count):
    with lzma.open(path(N, L), 'rt', encoding='utf8') as f:
        anchors, seeds = json.load(f)
    prev = pivots(rows)
    assert len(anchors) == len(seeds) == count and len(set(anchors)) == count
    free = [i for i in range(size) if i not in prev]
    result = []
    for r, data in enumerate(seeds):
        assert len(data) == len(free) and all(type(x) is int for x in data)
        v = [0]*size
        for j, val in zip(free, data):
            v[j] = val
        for j, row in sorted(prev.items()):
            v[j], rem = divmod(-sum(v[i]*w for i, w in row.items() if i != j), row[j])
            assert rem == 0
        assert all(bool(v[j]) == (i == r) for i, j in enumerate(anchors))
        assert all(sum(v[i]*w for i, w in row.items()) == 0 for row in rows)
        result.append(v)
    return result


def contact(B, V):
    p = s.Symbol('p')
    prefix = [(0, 1, 4+i, 7-i, 9+j, 12-j) for i, j in product(range(2), repeat=2)]
    terms = defaultdict(dict)
    for i, a in enumerate(B):
        if a[:6] in prefix:
            terms[a[6:]][a[:6]] = i
    n = len(V)
    if not terms or not n:
        return 0
    # Keep a simultaneous Q-row basis for the four raw groups of columns.
    C = s.Matrix([[v[row[b]] if b in row else 0 for b in prefix for v in V]
                  for row in terms.values()])
    ids = DomainMatrix.from_Matrix(C.T).rref()[1]
    R = C[list(ids), :]
    x, y, z, w = [R[:, i*n:(i+1)*n] for i in range(4)]
    H = ((3*p+1)**2*(w-p*(y+z)+p*p*x)
         +(9*p**3+43*p**2+19*p+1)*(y-p*x)
         -4*(p-1)**2*(2*p+1)*x)
    return DomainMatrix.from_Matrix(H.applyfunc(s.expand)).rank()


def cross_check():
    """Compare the Jack matrices with the independent monomial counts in B.30.

    No large-shell certificate enters these nine sectors. The two columns
    count multiplets before and after the six-body condition at generic p.
    """
    expected = {
        6: [(3, 2), (1, 1), (3, 3), (0, 0)],
        8: [(4, 2), (2, 1), (6, 5), (2, 2), (4, 4)],
    }
    for N, blocks in expected.items():
        for L, target in enumerate(reversed(blocks)):
            B = roots(N, L)
            R = translation(B)
            M = DomainMatrix(dict(enumerate(R)), (len(R), len(B)), s.ZZ)
            V = M.nullspace().to_list()
            assert (len(V), len(V)-contact(B, V)) == target, (N, L)
        print(f"N={N} Jack and monomial multiplicities agree in all spin sectors")


def check(N, L):
    size, count, rank, lower = CASES[N, L]
    B = roots(N, L)
    assert len(B) == size
    V = recover(N, L, translation(B), size, count)
    assert contact(B, V) == rank and count-rank == lower
    print(f"N={N} L={L} roots={size} independent={count} "
          f"generic rank={rank} surviving multiplets>={lower}", flush=True)


if __name__ == "__main__":
    cross_check()
    for key in CASES:
        check(*key)
