"""Generate exact divided-derivative tables for I, A06--A07 (both statistics).

python -B checks/series_contact.py --p 4 --out logs/tables 21 22
With no arguments compare all published p=2 tables, then test p=1,3,4.
Each (N_phi,k,m) group is one multiplet. No extra metric factors are required.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
import csv
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations
from math import comb, factorial, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def indices(k, m, N_phi, fermion, lo=0):
    if not k:
        if m == 0:
            yield ()
        return
    shift = fermion*k*(k-1)//2
    if not k*lo + shift <= m <= k*N_phi-shift:
        return
    for x in range(lo, min(N_phi, (m-shift)//k)+1):
        for t in indices(k-1, m-x, N_phi, fermion, x+fermion):
            yield (x,)+t


def sign(a):
    return (-1)**sum(x > y for x, y in combinations(a, 2))


def metric(a, N_phi):
    repeats = prod(factorial(n) for n in Counter(a).values())
    return Q(factorial(len(a)), repeats*prod(comb(N_phi, x) for x in a))


def clean(v):
    return {a: b for a, b in v.items() if b}


def ladder(v, N_phi, fermion, step):
    """step=-1 gives L_+, step=+1 gives L_- in the orbit-sum basis.

    For bosons the *target* multiplicity counts the possible preimages
    of one ordered monomial. A repeated fermionic index gives zero.
    """
    result = defaultdict(int)
    for a, c in v.items():
        for i, x in enumerate(a):
            if i and x == a[i-1]:
                continue
            y = x+step
            if y < 0 or y > N_phi:
                continue
            mult = 1+a.count(y)
            if fermion and mult > 1:
                continue
            b = tuple(sorted(a[:i]+(y,)+a[i+1:]))
            result[b] += mult*c*(x if step < 0 else N_phi-x)
    return clean(result)


def differences(k, pairs):
    out = {(0,)*k: 1}
    for i, j, d in pairs:
        v = defaultdict(int)
        for a, c in out.items():
            for h in range(d+1):
                b = list(a)
                b[i] += h
                b[j] += d-h
                v[tuple(b)] += (-1)**h*comb(d, h)*c
        out = clean(v)
    return out


@cache
def seed(k):
    """U_3,U_4,U_5 as labeled monomials, retaining a sorted representative."""
    if k == 3:
        return {(0, 0, 0): 1}
    result = defaultdict(Q)
    for i, j in combinations(range(k), 2):
        if k == 4 and i:
            continue
        others = [x for x in range(k) if x not in (i, j)]
        factors = [(i, j, 2 if k == 4 else 4)]
        factors += [(a, b, 2) for a, b in combinations(others, 2)]
        for a, c in differences(k, factors).items():
            if tuple(sorted(a)) == a:
                result[a] += Q(c, 2)
    return clean(result)


@cache
def low(k, p):
    """Multiply the previous direction by one more Vandermonde."""
    if p == 1:
        return seed(k)
    old = low(k, p-1)
    m = (0, 0, 0, 0, 4, 10)[k] + (p-1)*comb(k, 2)
    cap = max(a[-1] for a in old)+k-1
    perms = [(a, sign(a)) for a in permutations(range(k))]
    result = {}
    for b in indices(k, m, cap, p % 2 == 0):
        total = 0
        for a, w in perms:
            t = tuple(y-x for x, y in zip(a, b))
            if min(t) < 0:
                continue
            term = old.get(tuple(sorted(t)), 0)
            if term:
                total += term*w*(sign(t) if p % 2 else 1)
        if total:
            result[b] = total
    return result


def six(p, N_phi):
    h = 5*p+1
    assert N_phi >= h
    fermion = p % 2 == 0
    def u(i, j):
        return (0, p-1, 2*p+i, 3*p+1-i, 4*p+1+j, 5*p+2-j)
    raw = {u(1, 1): (3*p+1)**2, u(0, 1): 9*p**3+43*p**2+19*p+1,
           u(0, 0): -4*(p-1)**2*(2*p+1)}
    raw = {a: b for a, b in raw.items() if b and a[-1] <= N_phi}
    # Apply the angular momentum projector (95) by Horner recursion.
    # 6! times the initial Riesz vector has integer entries.
    v = {a: int(factorial(6)*b/metric(a, N_phi)) for a, b in raw.items()}
    assert all(v[a]*metric(a, N_phi) == factorial(6)*b for a, b in raw.items())
    up = [v]
    while (nxt := ladder(up[-1], N_phi, fermion, -1)):
        up.append(nxt)
    twoJ = 6*(N_phi-h)
    ket, scale = up.pop(), 1
    while up:
        r = len(up)
        scale *= -r*(twoJ+r+1)
        row = defaultdict(int, ladder(ket, N_phi, fermion, 1))
        for a, c in up.pop().items():
            row[a] += scale*c
        ket = clean(row)
    ket = {a: Q(b, scale*factorial(6)) for a, b in ket.items()}
    assert ket and not ladder(ket, N_phi, fermion, -1)
    assert sum(metric(a, N_phi)*b*b for a, b in ket.items()) == sum(
        b*ket.get(a, 0) for a, b in raw.items())
    return ket


def channels(p, N_phi):
    for m in range((p-1) % 2, min(p-1, N_phi+1), 2):
        yield 2, m, {a: v for a, v in differences(2, [(0, 1, m)]).items()
                     if a[0] <= a[1]}
    for k, m, cap in ((3, 3*p-3, 2*(p-1)), (4, 6*p-2, 3*(p-1)+2),
                      (5, 10*p, 4*p)):
        if N_phi >= cap:
            yield k, m, low(k, p)
    if N_phi >= 5*p+1:
        yield 6, 15*p+3, six(p, N_phi)


def table(p, N_phi):
    if p < 1 or N_phi < 0:
        raise ValueError("Require p>=1, N_phi>=0.")
    fermion = p % 2 == 0
    yield ['N_phi', 'k', 'm', '2J', 'ordered alpha', 'coefficient of divided derivative', 'Z']
    for k, m, ket in channels(p, N_phi):
        assert ket and not ladder(ket, N_phi, fermion, -1)
        assert all(sum(a) == m and len(a) == k and a[-1] <= N_phi for a in ket)
        d = {a: metric(a, N_phi)*c for a, c in ket.items()}
        Z = sum(ket[a]*v for a, v in d.items())
        assert Z > 0
        twoJ = k*N_phi-2*m
        assert twoJ >= 0
        # Check the first descendant, including repeated-orbital factors.
        down = ladder(ket, N_phi, fermion, 1)
        assert sum(metric(a, N_phi)*v*v for a, v in down.items()) == twoJ*Z
        alpha = list(indices(k, m, N_phi, fermion))
        assert set(ket) <= set(alpha)
        print(f"p={p} N_phi={N_phi} k={k} m={m} terms={len(ket)}/{len(alpha)}", flush=True)
        for a in alpha:
            yield [str(x) for x in (N_phi, k, m, twoJ, " ".join(map(str, a)), d.get(a, 0), Z)]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--p", type=int)
    parser.add_argument("--out", type=Path)
    parser.add_argument("flux", type=int, nargs="*")
    args = parser.parse_args()
    if args.p is None and args.flux:
        parser.error("Specify --p with flux values.")
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
    tasks = ([(args.p, N_phi) for N_phi in args.flux or [5*args.p+1]]
             if args.p is not None else
             [(2, N_phi) for N_phi in (6, 11, 12, 16, 21, 26)]
             + [(p, 5*p+t) for p in (1, 3, 4) for t in (1, 2)])
    for p, N_phi in tasks:
        rows = list(table(p, N_phi))
        reference = Path(__file__).with_name("contact_tables")/f"derivatives_F{N_phi}.tsv"
        if p == 2 and reference.is_file():
            with reference.open(encoding="utf-8-sig") as f:
                assert rows == list(csv.reader(f, delimiter="\t"))
        if args.out:
            path = args.out/f"derivatives_p{p}_F{N_phi}.tsv"
            with path.open("w", encoding="utf8", newline="") as f:
                csv.writer(f, delimiter="\t").writerows(rows)
    print("Series contact checks passed.")


if __name__ == "__main__":
    main()
