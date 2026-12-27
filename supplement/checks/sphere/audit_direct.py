"""Integer minors of the simultaneous triple restrictions E2, E3, E4.

Only the Python standard library is needed. The operators z^(d+r) d_z^r
act on two factors of det[z_j^a]. In a block of size three, an alternating
monomial with powers p,q,r contributes (q-p)(r-p)(r-q)/2 times the center
to the power p+q+r-3 after division by the internal Vandermonde. We sum
the full alternating orbit once by sorting the powers of the first input
determinant within that block. The other determinant and the operators
retain all their assignments. No exterior rows or stored matrices enter.
"""
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, prod


def sign(p):
    return (-1) ** sum(a > b for a, b in combinations(p, 2))


perms = [(p, sign(p)) for p in permutations(range(3))]


def powers(a, b, dr):
    d, r = dr
    t = a + b
    return t + d, (1 if r == 0 else t if r == 1 else t * (t - 1))


@lru_cache(None)
def fuse(A, B, R):
    if len(A) == 1:
        return powers(A[0], B[0], R[0])[1]
    total = 0
    for p, s in perms:
        for q, t in perms:
            (a, x), (b, y), (c, z) = [
                powers(A[i], B[p[i]], R[q[i]]) for i in range(3)
            ]
            total += s*t*x*y*z*(b-a)*(c-a)*(c-b)//2
    return total


@lru_cache(None)
def choose(seq, k, cut):
    # Select k labels for a block. The sign moves them to the front,
    # preserving order within each of the two parts.
    out = []
    for ids in combinations(range(len(seq)), k):
        cost = sum(seq[i][0] if isinstance(seq[i], tuple) else seq[i] for i in ids)
        if cost > cut:
            continue
        selected = tuple(seq[i] for i in ids)
        rem = tuple(x for i, x in enumerate(seq) if i not in ids)
        out.append((cost, (-1)**(sum(ids)-comb(k, 2)), selected, rem))
    return out


@lru_cache(None)
def rec(A, B, R, blocks):
    if not A:
        assert not B and not R and not blocks
        return 1
    k, h = blocks[0]
    # Minimal costs in unused lists bound the cost of the current list.
    v = sum(B[:k])
    w = sum(r[0] for r in R[:k])
    total = 0
    for i, s, a, aa in choose(A, k, h-v-w):
        for j, t, b, bb in choose(B, k, h-i-w):
            for m, u, r, rr in choose(R, k, h-i-j):
                if i+j+m == h:
                    c = fuse(a, b, r)
                    if c:
                        total += s*t*u*c*rec(aa, bb, rr, blocks[1:])
    return total


def mat(j):
    n = 2 + 3*j
    Q = tuple(range(n))
    base = tuple((d,r) for d in range(-2,j-1) for r in range(3) if d+r >= 0)
    assert len(base) == n-2
    M = []
    for b in (8,9,10):
        # Order y1,x,z,y2,... has the same alternating sign as x,z,y1,y2,...
        # Desired powers are 0,5,b,43-b,56,77, truncated to j centers.
        # Each center needs three extra powers for its internal Vandermonde.
        blocks = ((3,3), (1,5), (1,b), (3,46-b)) + tuple(
            (3,3+7*(2+3*(i-1))) for i in range(3,j+1)
        )
        M.append([rec(Q, Q, base + tuple((j-1,r) for r in pair), blocks)
                  for pair in combinations(range(3),2)])
    return M


def det(M):
    return sum(s*prod(M[i][p[i]] for i in range(3)) for p,s in perms)


def multiply(A, B):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python without -O.')
    for j, expected in [(2,22000), (3,48540), (4,1072)]:
        M = mat(j)
        print('E', j, 'rows', M, 'det', det(M), 'mod', det(M)%65521)
        assert det(M)%65521 == expected
        if j >= 3:
            G = [[132,144,-432*j+144], [0,132,108], [0,0,132]]
            assert multiply(prior, G) == M
        prior = M
