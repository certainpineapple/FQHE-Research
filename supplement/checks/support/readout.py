"""Certificate for the nine-electron coefficient map. Only standard Python."""
from itertools import combinations
from functools import lru_cache
from math import prod

P = 65521
labels = [(d, r) for d in range(-2, 3) for r in range(3) if d + r >= 0]
cols = [c for c in combinations(range(len(labels)), 9)
        if sum(labels[i][0] for i in c) == 0]


def bits(mask):
    while mask:
        lo = mask & -mask
        yield lo.bit_length()-1
        mask ^= lo


def sign(mask, j):
    return -1 if (mask >> (j+1)).bit_count() % 2 else 1


def row(xs, cols=cols, basis=labels, reverse_order=False, physical_flux=None):
    """Expansion in z^(xs) of det D_i(z_j) Delta^2 with D=z^(d+r) partial^r.
    reverse_order=True uses D=partial^r z^(d+r) instead.
    If physical_flux=F, use the fully projected spherical weight (4)
    and supply the allowed rows for that flux explicitly.
    """
    m = len(xs)
    ways = [[[] for _ in range(len(basis))] for _ in xs]
    for k,x in enumerate(xs):
        for i,(d,r) in enumerate(basis):
            t = x-d
            if physical_flux is None:
                c = prod((x+r if reverse_order else t)-j for j in range(r))
            else:
                c = prod(x+j for j in range(1,r+1))*prod(
                    physical_flux-x+j for j in range(1,3-r))
            if 0 <= t <= 2*m-2 and c:
                ways[k][i] = [(u,t-u,c) for u in range(max(0,t-m+1),min(m-1,t)+1)]

    @lru_cache(None)
    def f(R,A,B):
        if R==0:
            return 1
        k = R.bit_count()-1
        result = 0
        for i in bits(R):
            r = R^(1<<i)
            s = sign(R,i)
            for a,b,c in ways[k][i]:
                if (A>>a)&1 and (B>>b)&1:
                    x,y = A^(1<<a),B^(1<<b)
                    if x>y:
                        x,y=y,x
                    result += s * sign(A,a) * sign(B,b) * c * f(r,x,y)
        return result
    full = 2**m-1
    ans = [f(sum(1<<i for i in col),full,full) for col in cols]
    f.cache_clear()
    return ans


def add(basis, vec):
    v=[i%P for i in vec]
    for j in range(len(v)):
        a=v[j]
        if not a:
            continue
        if j not in basis:
            ia=pow(a,-1,P)
            basis[j]=[(b*ia)%P for b in v]
            return a
        v=[(b-a*c)%P for b,c in zip(v,basis[j])]
    return 0


def find_rows():
    U={}
    for xs in combinations(range(2,19),9):
        if sum(xs)!=72:
            continue
        v=row(xs)
        a=add(U,v)
        if a:
            print(len(U),xs,a,flush=True)
        if len(U)==len(cols):
            return


test_rows = [(2,3,4,5,6)+tail for tail in [
    (7,12,15,18), (7,12,16,17), (7,13,14,18), (7,13,15,17),
    (7,14,15,16), (8,12,15,17), (9,10,15,18), (9,10,16,17), (9,11,15,17)
]]
extended_rows = test_rows + [(2,3,4,5,6,9,12,14,17)]

def det_mod(mat):
    mat=[list(v) for v in mat]
    det=1
    for i in range(len(mat)):
        j=next((k for k in range(i,len(mat)) if mat[k][i]%P),None)
        if j is None:
            return 0
        if j!=i:
            mat[i],mat[j]=mat[j],mat[i]
            det=-det
        det=det*mat[i][i]%P
        for k in range(i+1,len(mat)):
            a=mat[k][i]*pow(mat[i][i],-1,P)
            mat[k]=[(x-a*y)%P for x,y in zip(mat[k],mat[i])]
    return det%P


def verify():
    assert all(P%j for j in range(2,int(P**0.5)+1))
    assert len(cols)==len(test_rows)==9
    assert all(len(set(xs))==9 and min(xs)>=2 and sum(xs)==72 for xs in test_rows)
    for b in [False,True]:
        mat=[row(xs, reverse_order=b) for xs in test_rows]
        print("basis", "B" if b else "A", "det mod", P, "=", det_mod(mat))
        assert det_mod(mat)==12128
        assert all(xs[0]==2 and xs[1]>=3 and sum(xs)==72 for xs in extended_rows)
        assert sum(d for d,r in labels[:9])==-1
        extended=[row(xs,reverse_order=b)+row((1,)+xs[1:],
                  cols=[tuple(range(9))],reverse_order=b) for xs in extended_rows]
        print("extended det mod", P, "=", det_mod(extended))
        assert det_mod(extended)==9076
    # The balanced 3+3+3 column, with its signs restored to the row order used in (1).
    ordered=[labels.index((a-r,r)) for r in range(3) for a in range(3)]
    pos=cols.index(tuple(sorted(ordered)))
    sig=(-1)**sum(i>j for t,i in enumerate(ordered) for j in ordered[t+1:])
    print("balanced B column (1-based), orientation",pos+1,sig)
    print("nine rows",test_rows)
    return mat


if __name__=='__main__':
    verify()
