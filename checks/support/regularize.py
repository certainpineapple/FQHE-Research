"""Exact coefficient tests of the F04 removable-pole argument.

Polynomials over ZZ with commuting square-zero variables stored by bit mask.
Multiplication by the common denominator is performed before extracting jets.
"""
from itertools import combinations
from math import prod
from sympy.polys.domains import ZZ
from sympy.polys.rings import ring

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def mul(A, B):
    out = {}
    for i, x in A.items():
        for j, y in B.items():
            if i & j == 0:
                out[i | j] = out.get(i | j, 0) + x*y
    return {m: f for m, f in out.items() if f}


def power(A, n):
    out = {0: 1}
    for _ in range(n):
        out = mul(out, A)
    return out


def cleared_factor(p, i, j, difference):
    # difference^l * (1 - p*(eta_i-eta_j)/difference)^(1/p).
    l = min(2, p)
    out = {0: difference**l, 1 << i: -difference**(l-1),
           1 << j: difference**(l-1)}
    if p > 1:
        out[(1 << i) | (1 << j)] = p-1
    return out


def exterior(p):
    # One external ordinary point x and one external special point w at b.
    # y carries the internal special column at t. eta_y=1, eta_w=2 (masks).
    R, y, t, x, w, b = ring("y,t,x,w,b", ZZ)
    H = cleared_factor(p, 0, 1, t-b)
    H = mul(H, power({0: y-x, 1: 1}, p))
    H = mul(H, power({0: y-w, 1: 1, 2: -1}, p))
    H = mul(H, {0: y-b, 1: 1, 2: p})
    H = mul(H, {0: x-t, 1: p})
    H = mul(H, {0: w-t, 1: p, 2: 1})
    for m, f in H.items():
        if m & 1:
            assert f.compose(y, t) == 0
            assert f.exquo(y-t).degree(y) <= 2*p
        else:
            assert f.degree(y) <= 2*p+1


def internal(k, u, p, active):
    names = [f"x{i}" for i in range(k)] + [f"v{i}" for i in range(u)]
    R, *variables = ring(",".join(names), ZZ)
    z, v = variables[:k], variables[k:]
    l = min(p, 2)
    delta = prod(((b-a)**p for a, b in combinations(z, 2)), start=R.one)
    coeffs = {0: R.one}
    for i, j in combinations(range(u), 2):
        coeffs = mul(coeffs, cleared_factor(p, i, j, v[i]-v[j]))
    for i in range(u):
        for a in range(k):
            if a == i:
                continue
            factor = {0: z[a]-v[i], 1 << i: p}
            if a < u:
                factor[1 << a] = 1
            coeffs = mul(coeffs, factor)
    # The complementary mask selects the derivatives in the translated Delta.
    selected = [i for i in range(u) if active & (1 << i)]
    before, after = R.zero, R.zero
    for m, f in coeffs.items():
        if m & ~active:
            continue
        derivative = delta
        for i in selected:
            if not m & (1 << i):
                derivative = derivative.diff(z[i])
        before += f*derivative
        for i in selected:
            assert f.degree(v[i]) <= k-1+l*(u-1)
            f = (f-f.compose(v[i], z[i])).exquo(z[i]-v[i])
        if f:
            for i in range(k):
                bound = k-2+(1+l)*(u-1) if i in selected else u-int(i < u)
                assert f.degree(z[i]) <= bound
        after += f*derivative
    for i in selected:
        assert before.compose(v[i], z[i]) == 0
    assert before == after*prod((z[i]-v[i] for i in selected), start=R.one)
    return bool(before)


if __name__ == "__main__":
    for p in (1, 2, 3):
        exterior(p)
        print(f"exterior compensation p={p} passed", flush=True)
    for k, u, p in [(1, 1, 1), (2, 1, 2), (2, 2, 1), (2, 2, 2),
                    (2, 2, 3), (3, 2, 1), (3, 2, 2), (3, 3, 1), (3, 3, 2)]:
        nonzero = sum(internal(k, u, p, active) for active in range(1 << u))
        assert nonzero
        print(f"k={k} u={u} p={p} tested={1 << u} nonzero={nonzero}", flush=True)
