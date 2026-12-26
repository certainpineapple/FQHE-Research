"""Independent checks of D04--D06. No numerical pseudoinverses.

Check the first possible nondecaying order, the 3x3 coefficient formula,
and a sample of the exact three-particle tail against the direct contact.
"""
from functools import cache
from math import comb, factorial
import sympy as s
from series_clusters import block, relative_basis, projected_resolvent, restrict

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def dimensions():
    # Each fixed cyclotron word leaves a homogeneous polynomial of degree d.
    for r in range(1, 65):
        for d in (6*r, 6*r+1, 11*r+8):
            dim = lambda k: comb(d-k+2, 2)
            codim = 6*(dim(0)-dim(r)) - dim(0)+dim(6*r)
            local = {}
            for g in [2, 3]:
                local[g] = sum(g*min(j+1, r)-min(j+1, g*r)
                               for j in range(3*r))
                assert local[g] == comb(g, 2)*r*r
            assert codim == 4*local[3]+3*local[2] == 15*r*r
    print("Compatibility codimensions passed.", flush=True)


def explicit_four():
    for p in range(3, 9):
        H, M, I = block(2, p, p-3)
        idx = [i for i, st in enumerate(I) if not any(a for a, b in st)]
        U, resolve = projected_resolvent(H, M, idx, I, p)
        norm = (U.T*restrict(M, idx)*U)[0]
        a, b = map(s.Integer, (p-2, p-1))
        T = s.Matrix([[1, -s.sqrt(a), s.sqrt(a*b)/2],
                      [0, 2/s.sqrt(a), -2*s.sqrt(b/a)],
                      [0, 0, s.sqrt(2/(a*b))]])
        K = a*b*T.T*T/4
        mu = s.Rational((p+1)*(p+4), 4)
        g0 = 4/(a*b)+a/b+a*b/2
        assert s.simplify(K.inv()[0, 0]-g0) == 0
        assert norm*resolve(0)[0][0, 0] == g0
        gm = s.simplify((K+mu*s.eye(3)).inv()[0, 0])
        assert norm*resolve(mu)[0][0, 0] == gm
        delta = (1-gm/g0)/((mu-1+gm/g0)*g0)
        assert delta > 0
        print(f"p={p}  delta4={delta}  decimal={float(delta):.10f}", flush=True)


def short(K, low):
    # For a PSD form any basis of the column image of D gives a valid
    # principal inverse. This also covers the singular case without a norm.
    high = [i for i in range(K.rows) if i not in low]
    sub = K.extract(high, high)
    which = sub.rref()[1]
    pivots = [high[i] for i in which]
    G = K.extract(low, pivots)
    S = K.extract(low, low)
    if pivots:
        S -= G*K.extract(pivots, pivots).inv(method='DM')*G.T
    return S


@cache
def pair(p, degree):
    H, M, I = block(2, p, degree)
    low = [i for i, st in enumerate(I) if not any(a for a, b in st)]
    return {I[j]: i for i, j in enumerate(low)}, short(H, low)


def three(p, m):
    # Construct the full three-body contact first. Restrict to zero guiding
    # COM, eliminate higher physical LLs and subtract independent pair shorts.
    H, M, I = block(3, p, m)
    low = [i for i, st in enumerate(I) if not any(a for a, b in st)]
    R = relative_basis(I, p)
    Y = R.extract(low, range(R.cols))
    lead = Y.rref()[1]
    assert all(Y[:, i].is_zero_matrix for i in range(R.cols) if i not in lead)
    U = Y[:, lead]
    S = short(R.T*H*R, lead)
    def entry(i, j):
        a, b = I[low[i]], I[low[j]]
        out = 0
        for u, orb in enumerate(a):
            for v, orb2 in enumerate(b):
                if orb != orb2:
                    continue
                basis, V = pair(p, m-orb[1])
                left = basis[a[:u]+a[u+1:]]
                right = basis[b[:v]+b[v+1:]]
                out += (-1)**((u+v)*(p+1))*factorial(orb[1])*V[left, right]
        return out
    T = s.Matrix(len(low), len(low), entry)
    pair_form = U.T*T*U
    assert S == pair_form
    if p >= 3:
        assert not pair_form.is_zero_matrix
    print(f"p={p}  m={m}  relative LLL size={len(lead)}  C3=0", flush=True)


@cache
def pair_block(p, j):
    """Rational 3x3 matrix from ordered jets, in the scaled basis of (D.41)."""
    a, b = j+1, j+2
    weight = s.Rational(2)**(j-p+1)*factorial(p-1)/factorial(j)
    first = s.Matrix([1, -a, a*b])
    second = s.Matrix([0, 2, -4*b])
    third = s.diag(0, 0, 1)
    K = first*first.T
    if j+2 <= p-1:
        K += second*second.T+8*third
    if j+4 <= p-1:
        K += 16*third
    return K*weight, s.diag(1, a, 4*a*b)


@cache
def direct_pair(p, j):
    """Independent relative block from the original one-particle basis."""
    K, M, I = block(2, p, j)
    R = relative_basis(I, p)
    F, G = R.T*K*R, R.T*M*R
    assert F.shape == (3, 3)
    low = [q for q, st in enumerate(I) if not any(a for a, b in st)]
    Y = R.extract(low, range(R.cols))
    assert Y.rref()[1] == (0,) and Y[:, 1:].is_zero_matrix
    assert G[0, 1:].is_zero_matrix
    return F, G


def excess(p, j, k, make):
    if j == k == p-1:
        return s.S.Zero
    K, M = make(p, j)
    L, N = make(p, k)
    H = s.kronecker_product(K, N)+s.kronecker_product(M, L)
    a = 1/(K.inv()[0, 0]*M[0, 0]) if j < p-1 else 0
    b = 1/(L.inv()[0, 0]*N[0, 0]) if k < p-1 else 0
    return 1/(H.inv(method='DM')[0, 0]*M[0, 0]*N[0, 0])-a-b


def limits(p, verify=False):
    """Return (width, j, k) for even and odd relative-degree subsequences."""
    from itertools import combinations_with_replacement
    assert p >= 3
    candidates = []
    for j, k in combinations_with_replacement(range((p-1) % 2, p, 2), 2):
        d = excess(p, j, k, pair_block)
        assert d >= 0
        if verify:
            assert d == excess(p, j, k, direct_pair)
        candidates.append((d, j, k))
    even = max(candidates)
    odd = max(entry for entry in candidates if entry[1] != entry[2])
    assert even[0] >= odd[0] > 0
    if p == 3:
        assert (even[0], odd[0]) == (s.Rational(460, 2527), s.Rational(2917, 64099))
    if p == 4:
        assert (even[0], odd[0]) == (s.Rational(19684, 39429), s.Rational(5453, 217646))
    print(f"p={p}  even m: {even}  odd m: {odd}", flush=True)
    return even, odd


def verify_maxima():
    # D.45--D.46 reduce larger p to j,k <= 6 at p=11,12.
    q = s.Rational
    expected = {
        3: ((q(460,2527),0,0), (q(2917,64099),0,2)),
        4: ((q(19684,39429),1,1), (q(5453,217646),1,3)),
        5: ((q(32925919,41862330),0,2),)*2,
        6: ((q(2600,1141),1,1), (q(415782599808,307556312987),1,3))
    }
    for p in range(3, 13):
        even, odd = limits(p, verify=(p <= 10))
        if p <= 6:
            assert (even, odd) == expected[p]
            continue
        norm = q(factorial(p-1),2**(p-1))
        target = (((q(47500101535,109987338786),0,2),)*2 if p % 2
                  else ((q(2080,3423),1,1), (q(80269201736,237404127415),1,3)))
        assert tuple((x/norm,j,k) for x,j,k in (even,odd)) == target
        assert odd[0]/norm > q(8,45)
        if p >= 11:
            for j in range((p-1) % 2,7,2):
                assert pair_block(p,j)[0]/norm == pair_block(p+2,j)[0]/q(
                    factorial(p+1),2**(p+1))



if __name__ == "__main__":
    dimensions()
    explicit_four()
    verify_maxima()
    for p in range(1, 5):
        three(p, 3*(p+3)-1)
