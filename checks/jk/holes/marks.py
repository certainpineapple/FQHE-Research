"""Exact certificate for the four unpaired particles. Standalone; no repository inputs.
The two large-k maximal minors are taken in the *unreduced* coefficient matrix.
"""
from itertools import combinations_with_replacement as cw, product
import sympy as s

if not __debug__:
    raise ValueError("Use Python with assertions enabled.")
k, L, g, z = s.symbols("k L gamma z")
g0 = s.Rational(4, 3)
keep = [
    [*range(17), 22, 23, 24, 26, 27, 29],
    [0, 1, 2, 3, 4, 7, 8, 11, 12, 14, 18, 19, 20, 21, 22, 23],
]


def key(marks, powers):
    return tuple(sorted(zip(marks, powers), key=lambda p: (-p[0], p[1])))


def matrix(parity):
    columns = sorted({key(m, a)
                      for m in ((1, 1, 1, 1), (2, 1, 1), (2, 2))
                      for a in product(range(3), repeat=len(m))
                      if sum(a) % 2 == parity})
    rows = []
    # Three single marks; contract the fourth marked vector with (1,0,1).
    for a in cw(range(3), 3):
        if sum(a) % 2 != parity:
            continue
        row = [0]*len(columns)
        for j in range(3):
            m = [1, 1, 1]
            m[j] += 1
            row[columns.index(key(m, a))] += g
        for j in (0, 2):
            row[columns.index(key((1,)*4, (*a, j)))] += 1
        rows.append(row)
    # Collision of one double mark with an empty centre.  Expand each
    # coefficient of a marked monomial and the common centre separately.
    for rest in ((1, 1), (2,)):
        m = (2, *rest)
        b = k-len(m)
        for a in cw(range(3), len(rest)):
            for degree in range(5):
                if (degree+sum(a)) % 2 != parity:
                    continue
                row = [0]*len(columns)
                for i in range(3):
                    if degree-i in (0, 2):
                        pos = (i, *a)
                        q = (k-L-sum(pos))/2
                        row[columns.index(key(m, pos))] += b-q if degree == i else q
                    if degree == i+1:
                        pos = (i, *a)
                        for j, power in enumerate(pos):
                            if power < 2:
                                raised = list(pos)
                                raised[j] += 1
                                row[columns.index(key(m, raised))] -= power+1
                    if 0 <= degree-i <= 2:
                        split = key((1, 1, *rest), (i, degree-i, *a))
                        row[columns.index(split)] -= 1
                rows.append(row)
    return columns, s.Matrix(rows)


def determinant(A):
    # Exact Schur complements. Never divide by a parameter-dependent entry.
    assert A.rows == A.cols
    factor = s.Integer(1)
    while A.rows:
        options = [(s.count_ops(A.row(i))+s.count_ops(A.col(j)), i, j)
                   for (i, j), value in A.todok().items() if value.is_Rational and value]
        if not options:
            break
        _, i, j = min(options)
        a = A[i, j]
        rem_i = [h for h in range(A.rows) if h != i]
        rem_j = [h for h in range(A.cols) if h != j]
        factor *= (-1)**(i+j)*a
        A = (A.extract(rem_i, rem_j)
             - A.extract(rem_i, [j])*A.extract([i], rem_j)/a).applyfunc(s.expand)
    return s.expand(factor*A.det(method="domain-ge"))


def certificate(parity):
    cols, mat = matrix(parity)
    assert mat.shape == [(30, 23), (25, 16)][parity]
    det = determinant(mat[keep[parity], :])
    print("parity", parity, "shape", mat.shape, "raw rows", keep[parity])
    print("det =", s.factor(det))
    d = k-L
    x, y = k-6, L
    if not parity:
        pre = -(k+L-4)**2*(k+L-2)*s.prod(k+i*(g-1) for i in (3, 4, 5))/16
        residual = (
            L*(18*d**2-18*d+104) + 9*d**3-36*d**2-56*d-96
            + z*(108*L*d+192*L+54*d**2-228*d-576)
            + z**2*(288*L+144*d-864))
        scale = 9
    else:
        pre = -2*(k+L-5)*(k+4*(g-1))
        residual = (
            3*x**4+6*x**3*y+58*x**3+3*x**2*y**2+101*x**2*y+376*x**2
            +46*x*y**2+492*x*y+818*x+3*y**3+143*y**2+533*y-7
            +3*z*(10*x**3+20*x**2*y+120*x**2+10*x*y**2+184*x*y+334*x
                   +64*y**2+256*y-128)
            +3*z**2*(24*(x+y)**2+96*(x+y)-120))
        scale = 3
    assert not s.expand((det*scale-pre*residual).subs(g, g0+z))
    # A coefficient proof on disjoint sectors, including z=0.
    u, v = s.symbols("u v")
    substitutions = ([{k: 6+u, L: 6+u-i} for i in (0, 2, 4)]
                     + [{k: 6+u+v, L: v}]) if not parity else [
                         {k: 7+u, L: v}, {k: 6, L: 1+v}]
    for sub in substitutions:
        P = s.Poly(residual.subs(sub), u, v, z)
        assert P.TC() > 0 and min(P.coeffs()) > 0
        print("  sector", sub, "positive terms", len(P.coeffs()), "constant", P.TC())
    # Small k: use valid columns only. For every displayed rank select
    # a raw minor of that size and check its polynomial over gamma>=4/3.
    small = {3: (0, 2, 1, 0), 4: (2, 1, 1, 0, 0), 5: (0, 1, 0, 0, 0, 0)}
    for K, target in small.items():
        for spin in range(K+1):
            if (K-spin) % 2 != parity:
                continue
            allowed = [i for i, c in enumerate(cols)
                       if 0 <= K-spin-sum(a for _, a in c) <= 2*(K-len(c))]
            m = mat[:, allowed].subs({k: K, L: spin})
            at0 = m.subs(g, g0)
            indices = list(at0.rref()[1])
            ids = list(at0[:, indices].T.rref()[1])
            assert len(allowed)-len(indices) == target[spin]
            sub = m.extract(ids, indices)
            p = s.Poly(determinant(sub).subs(g, g0+z), z)
            assert p.TC() and all(v*p.TC() > 0 for v in p.coeffs())
            print(f"  k={K} L={spin} cols={len(allowed)} rank>={len(indices)} "
                  f"null<={target[spin]} rows={ids} cols(raw)={[allowed[i] for i in indices]} "
                  f"det(z)={s.factor(p.as_expr())}")


if __name__ == "__main__":
    for parity in [0, 1]:
        certificate(parity)
    print("PASS: gamma >= 4/3, including the JK endpoint")
