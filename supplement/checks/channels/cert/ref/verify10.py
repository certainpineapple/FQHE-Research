"""Certificate for the D_{10,95} exclusion at m_9 >= 75.

Requires Python 3.10+, NumPy, compiled exact10.cpp and two csv files.
No other repository modules, precomputed local columns, or wave functions.
"""
from itertools import accumulate
from pathlib import Path
from math import comb, factorial
import ctypes as ct
import sys
import numpy as np

if not __debug__:
    raise RuntimeError('Run with Python assertions enabled.')
here = Path(__file__).resolve().parent
lib = ct.CDLL(str(here / ('exact10.dll' if sys.platform == 'win32' else 'exact10.so')))
I = np.ctypeslib.ndpointer(np.int32, flags='C_CONTIGUOUS')
O = np.ctypeslib.ndpointer(np.uint32, flags='C_CONTIGUOUS')
lib.ranker.argtypes = [ct.c_int, I, I, I]
lib.solve.argtypes = [ct.c_int, I]
lib.coefficients.argtypes = [ct.c_int] * 3 + [I, I, O]
lib.solve.restype = lib.coefficients.restype = None
P = 65521
assert all(P % i for i in range(2, 257))

def rank(M):
    """Exact Gaussian elimination modulo P. Entries and products fit int64."""
    A = np.asarray(M % P, dtype=np.int64)
    r = 0
    for j in range(A.shape[1]):
        nz = np.flatnonzero(A[r:, j])
        if not len(nz):
            continue
        i = r + nz[0]
        A[[i, r]] = A[[r, i]]
        A[r, j:] = A[r, j:] * pow(int(A[r, j]), -1, P) % P
        w = A[r+1:, j].copy()
        A[r+1:, j:] = (A[r+1:, j:] - w[:, None] * A[r, j:]) % P
        r += 1
        if r == len(A):
            break
    return r

def labels(t):
    # t is the fermionic degree of the first nonzero ten-electron term.
    # m9=75 and the lower bounds from equation (17) of the 15-electron note.
    s = [0, 0, 1, 3, 9, 18, 29, 42, 57, 75, t]
    C = t - 75
    limits = [max(s[i], t - (10-i)*C + s[10-i]) for i in range(11)]
    def go(a, remaining):
        i = len(a)
        k = 10-i
        if not k:
            if not remaining:
                yield a
            return
        lower = max(a[-1]+1 if a else 0, limits[i+1] - t + remaining,
                    remaining - (k-1)*C + comb(k-1, 2))
        upper = min(C-k+1, (remaining - comb(k, 2))//k)
        for j in range(lower, upper+1):
            yield from go(a+(j,), remaining-j)
    return list(go((), t))

def highest(B):
    """Sum of ten derivatives on increasing exponent labels, no output filter."""
    rows = {}
    for col, a in enumerate(B):
        for i, x in enumerate(a):
            if x and (not i or x > a[i-1]+1):
                b = a[:i] + (x-1,) + a[i+1:]
                rows.setdefault(b, []).append((col, x))
    rows = sorted(rows.values(), key=lambda v: (v[-1][0], len(v)))
    offsets = np.array([0] + list(accumulate(map(len, rows))), dtype=np.int32)
    entries = np.array([a for row in rows for a in row], dtype=np.int32)
    col, val = entries.T
    lib.setup(len(B))
    d = len(B) - lib.ranker(len(rows), offsets, col.copy(), val.copy())
    X = np.zeros((len(B), d), dtype=np.int32)
    if d:
        lib.solve(d, X)
        M = X[col].astype(np.int64) * val[:, None]
        assert not np.any(np.add.reduceat(M, offsets[:-1], axis=0) % P)
        assert rank(X) == d
    lib.setup(0)
    return X

def operators():
    # Minimal ten distinct shifts: -2,-1,-1,0,0,0,1,1,1,2, sum 1.
    # Requested sum 95-90=5 gives a maximal shift 2+(5-1)=6.
    rows = [(d,r) for d in range(-2,7) for r in range(3) if d+r >= 0]
    def go(first, count, total):
        if not count:
            if not total:
                yield ()
            return
        for i in range(first, len(rows)-count+1):
            if sum(d for d,r in rows[i:i+count]) > total:
                break
            for tail in go(i+1, count-1, total-rows[i][0]):
                yield (rows[i],)+tail
    return list(go(0, 10, 5))

def columns(A):
    ops = operators()
    assert len(ops) == 261
    # Each integer coefficient is bounded by the number of choices of
    # two permutations times an upper bound for all falling factorials.
    assert factorial(10)**2 * 18**20 < 2**127
    out = np.empty((len(A), len(ops), 4), np.uint32)
    lib.coefficients(10, len(A), len(ops), np.ascontiguousarray(A, dtype=np.int32),
                     np.ascontiguousarray(ops, dtype=np.int32), out)
    Y = out[:,:,3].view(np.int32).astype(object)
    for j in (2,1,0):
        Y = Y*(1<<32) + out[:,:,j].astype(object)
    return Y

def run():
    for t, n, d in ((94,4577,0),(95,6741,9)):
        B = labels(t)
        assert len(B) == n
        X = highest(B)
        assert X.shape == (n, d)
        print('degree', t, 'labels', n, 'ker derivative mod 65521', d, flush=True)
    A = np.loadtxt(here/'d1095_rows.csv', dtype=np.int64, delimiter=',')
    assert A.shape == (255, 10) and len(set(map(tuple,A))) == 255
    assert np.all(A >= 0) and np.all(np.diff(A, axis=1) > 0)
    assert np.all(A.sum(axis=1) == 95)
    Y = columns(A)
    K = np.loadtxt(here/'d1095_null.csv', dtype=np.int64, delimiter=',').T
    assert K.shape == (261,15) and rank(K) == 15
    assert not np.any(Y @ K.astype(object))
    assert rank(Y) == 246
    print('selected D10,95', Y.shape, 'rational rank 246, 15 integer relations', flush=True)
    index = {a:i for i,a in enumerate(B)}
    restricted = np.zeros((len(A),9), dtype=np.int64)
    for j,a in enumerate(A):
        i = index.get(tuple(a))
        if i is not None:
            restricted[j] = X[i]
    assert rank(np.column_stack([Y, restricted])) == 255
    print('rank of [D10,95 | restricted kernel] mod 65521 = 255')
    print('All checks passed.')

if __name__ == '__main__':
    run()
