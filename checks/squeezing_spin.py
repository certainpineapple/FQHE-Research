"""Paper I A08, N=10, p=2. Run python -B checks/squeezing_spin.py.

Start with the entire Lz=0 sector. Produce and certify a full basis of
singlets, then require all coefficients outside the legal descendants
to vanish. No clustering equations or projected CF determinants enter.
"""
from math import comb, gcd, lcm
from random import Random

from squeezing import (apply, count, descendants, derivative, kernel_vectors,
                       pivots_of, root, sector)

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def ladders(full, N_phi):
    """Edges (j,i,x) at adjacent weights. The reverse coefficient is N_phi+1-x."""
    current = full
    levels = []
    while True:
        lookup = {}
        edges = []
        for j, a in enumerate(current):
            for b, x in derivative(a, True):
                i = lookup.setdefault(b, len(lookup))
                edges.append((j, i, x))
        if not edges:
            return levels
        levels.append((len(lookup), edges))
        current = lookup


def singlet_column(index, size, N_phi, levels):
    """Apply sum_r (-1)^r L_-^r L_+^r/(r! (r+1)!) with a common denominator."""
    scale = lcm(*range(1, len(levels)+2))
    col = [0]*size
    col[index] = 1
    parts = [col]
    for r, (count, edges) in enumerate(levels, 1):
        v = [0]*count
        for j, i, x in edges:
            v[i] += x*col[j]
        assert all(x % r == 0 for x in v)
        col = [x//r for x in v]
        parts.append(col)
    v = [0]*len(col)
    for r in range(len(parts)-1, -1, -1):
        q = (-1)**r*(scale//(r+1))
        v = [a+q*b for a, b in zip(v, parts[r])]
        if r:
            col = [0]*len(parts[r-1])
            for j, i, x in levels[r-1][1]:
                col[j] += (N_phi+1-x)*v[i]
            assert all(x % r == 0 for x in col)
            v = [x//r for x in col]
    div = gcd(*v)
    return [x//div for x in v] if div else v


def full_spin_check():
    N = 10
    r = root(N, 2)
    N_phi = r[-1]
    full = list(sector(N, N_phi, True, sum(r)))
    allowed = descendants(r, True, unit=False)
    assert allowed == descendants(r, True, unit=True)
    levels = ladders(full, N_phi)
    assert len(levels) == sum(r)-comb(N, 2)
    # Every positive integer spin has exactly one vector at both Lz=0
    # and Lz=1. Independently count the full Lz=1 sector as a check.
    assert levels[0][0] == sum(1 for _ in sector(N, N_phi, True, sum(r)-1))
    assert len(allowed) == count(r, True, True)
    singlet_dim = len(full)-levels[0][0]
    print("Lz0, Lz1, squeezed, full singlets", len(full), levels[0][0],
          len(allowed), singlet_dim, flush=True)
    # The fixed seed only chooses trial columns and minors. All ranks are certified.
    rng = Random(907)
    paired = [i for i, a in enumerate(full)
              if all(x+y == N_phi for x, y in zip(a, reversed(a)))]
    # Include reflection-symmetric configurations explicitly.
    sample = rng.sample(paired, 5) + rng.sample(range(len(full)), singlet_dim+4)
    probes = rng.sample(range(len(full)), 2*singlet_dim)
    candidates = []
    for seed in sample:
        vec = singlet_column(seed, len(full), N_phi, levels)
        out = [0]*levels[0][0]
        for j, t, x in levels[0][1]:
            out[t] += x*vec[j]
        assert not any(out)
        candidates.append(vec)

    def rows(indices):
        for j in indices:
            yield {i: v[j] for i, v in enumerate(candidates) if v[j]}

    probes += rng.sample(paired, 8)
    chosen = list(pivots_of(rows(probes)))
    candidates = [candidates[i] for i in chosen]
    assert len(chosen) == singlet_dim
    outside = [i for i, a in enumerate(full) if a not in allowed]
    # Solve on some exterior rows first. A direct check on *every* exterior
    # row below certifies that this subsystem already has the whole rank.
    tests = rng.sample(outside, 3*singlet_dim) + [j for j in paired if j in outside][:10]
    pivots = pivots_of(rows(tests))
    coord = kernel_vectors(singlet_dim, pivots)
    for row in rows(outside):
        assert all(apply(row, c) == 0 for c in coord)
    root_row = next(rows([full.index(r)]))
    assert any(apply(root_row, c) for c in coord)
    print("certified basis, outside, outside rank, kernel",
          len(chosen), len(outside), len(pivots), len(coord), flush=True)
    assert len(coord) == (N+2)//4


if __name__ == '__main__':
    full_spin_check()
