"""Paper B09. Exact eight-electron projection. Python 3 standard library only.

No stored wavefunctions or precomputed Slater amplitudes are used.
The sole modular calculation picks probes by exhibiting nonzero minors.
All ranks involving projected amplitudes are computed over the rationals.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
from math import comb, factorial, gcd, lcm, prod
from fractions import Fraction

if not __debug__:
    raise RuntimeError("This check requires assertions.")


def sign(x):
    return (-1)**sum(a > b for a,b in combinations(x,2))


def test_functionals(L):
    """Complete a basis of translations by contacts, then by coordinates."""
    q = 65521
    order = lambda e: (e[-1]-e[0], e[-2]-e[1], e[-3]-e[2], e)
    columns = sorted((e for e in combinations(range(18),8) if sum(e)==68-L),key=order)
    index = {e:i for i,e in enumerate(columns)}
    pivots = {}

    def add(row):
        while row:
            j = min(row)
            if j not in pivots:
                inv = pow(row[j],-1,q)
                pivots[j] = {i:a*inv%q for i,a in row.items()}
                return True
            c = row[j]
            for i,a in pivots[j].items():
                r = (row.get(i,0) - c*a)%q
                if r:
                    row[i] = r
                else:
                    row.pop(i,None)
        return False
    # Translation equations on the electronic Slaters.
    for e in combinations(range(18),8):
        if sum(e) != 67-L:
            continue
        row = {}
        for i,x in enumerate(e):
            f = e[:i] + (x+1,) + e[i+1:]
            if f in index:
                row[index[f]] = x+1
        assert add(row)
    assert len(columns)-len(pivots)=={0:12, 1:10, 2:32}[L]
    # Each retained contact kills every zero mode. B06 gives the dimension
    # 4, 2, 5 for L=0, 1, 2, so no test outside the selected set is needed.
    contacts = []
    for cluster in ((0,1,2),(0,1,4,5),(0,1,4,7,8)):
        for e in reversed(columns):
            if set(cluster).issubset(e) and add({index[e]:1}):
                contacts.append({e:1})
    # A six-body test needs spectator sum 35-L and hence L=2, (16,17).
    if L==2:
        row = {(0,1,5,6,10,11,16,17):49,
               (0,1,4,7,10,11,16,17):283,
               (0,1,4,7,9,12,16,17):-20}
        if add({index[e]:c%q for e,c in row.items()}):
            contacts.append(row)
    assert len(columns)-len(pivots)=={0:4,1:2,2:5}[L]
    probes = [{e:1} for e in reversed(columns) if add({index[e]:1})]
    assert len(columns)==len(pivots)
    return contacts, probes


ordinary = tuple((l,i) for l in (0,1) for i in range(4+2*l))


def multiplets(L, levels):
    """Exact kernel of the spin raising map on each occupation sector."""
    if len(levels)==0:
        promoted = [()]
    elif len(levels)==1:
        l, = levels
        promoted = [((l,i),) for i in range(4+2*l)]
    else:
        assert levels==(2,2)
        promoted = list(combinations([(2,i) for i in range(8)],2))
    pivots = {}
    for rows in combinations(ordinary,8-len(levels)):
        for high in promoted:
            R = rows+high
            if sum(i-l for l,i in R)!=12-L:
                continue
            image = {}
            for j,(l,i) in enumerate(R):
                if i and (l,i-1) not in R:
                    image[R[:j]+((l,i-1),)+R[j+1:]] = Fraction(i)
            source = {R:Fraction(1)}
            while image:
                key = min(image)
                if key not in pivots:
                    pivots[key] = image,source
                    break
                top,pre = pivots[key]
                c = image[key]/top[key]
                for X,Y in ((image,top),(source,pre)):
                    for i,x in Y.items():
                        v = X.get(i,0)-c*x
                        if v:
                            X[i] = v
                        else:
                            X.pop(i,None)
            else:
                d = lcm(*(v.denominator for v in source.values()))
                yield {r:int(v*d) for r,v in source.items()}


def jastrow():
    """Pack multiplicities of the 15 possible input powers into 4-bit digits."""
    d = Counter()
    for s in permutations(range(8)):
        key = sum(1 << (4*(i+j)) for i,j in enumerate(s))
        d[key] += sign(s)
    return {key:v*prod(factorial((key>>(4*i))&15) for i in range(15))
            for key,v in d.items() if v}


J = jastrow()


@cache
def entry(e,row):
    l,i = row
    t = e-i+l
    if not 0<=t<=14:
        return 0,0
    # A common integer scale (2*l+3) falling l, same for the entire level.
    def fall(n,r):
        return prod(range(n-r+1,n+1))
    a = sum((-1)**j * comb(l,j)*fall(i,j)*fall(14-l+j,j)
            *fall(t,l-j)*fall(2*l+3-j,l-j) for j in range(l+1))
    return 1<<(4*t),a


@cache
def minor(E,R):
    if not E:
        return {0:1}
    out = defaultdict(int)
    for j,row in enumerate(R):
        key,c = entry(E[0],row)
        if c:
            if j%2:
                c = -c
            for k,v in minor(E[1:], R[:j]+R[j+1:]).items():
                out[key+k] += c*v
    return {k:v for k,v in out.items() if v}


splits = [(tuple(I),tuple(i for i in range(8) if i not in I),(-1)**sum(I))
          for I in combinations(range(8),4)]


def project(E,R):
    # Laplace expansion into four-row minors, grouped by the multiset of
    # exponents entering the two copies of Delta. Each pair is a coefficient
    # of the same labelled electronic monomial E.
    total = 0
    for left,right,s in splits:
        a = minor(E[:4],tuple(R[i] for i in left))
        if not a:
            continue
        b = minor(E[4:],tuple(R[i] for i in right))
        if b:
            total += s*sum(x*y*J.get(k+t,0) for k,x in a.items() for t,y in b.items())
    return total


def rank(rows):
    pivots = {}
    for row in rows:
        for i in range(len(row)):
            x=row[i]
            if not x:
                continue
            if i not in pivots:
                pivots[i]=row
                break
            pivot = pivots[i]
            row = [pivot[i]*y-x*z for y,z in zip(row,pivot)]
            g = gcd(*row)
            if g>1:
                row = [v//g for v in row]
    return len(pivots)


def run(L):
    contacts,probes = test_functionals(L)
    states = []
    data = [[] for f in contacts+probes]
    # L=2 needs only K=2 and K=3. The latter reaches the full target.
    sectors = {0:[(),(2,),(3,),(4,),(2,2)],
               1:[(),(2,)], 2:[(),(2,),(3,)]}
    for level in sectors[L]:
        inputs = list(multiplets(L,level))
        states.extend(inputs)
        rows = {r for vec in inputs for r in vec}
        for f,values in zip(contacts+probes,data):
            amp = {R:sum(c*project(E,R) for E,c in f.items()) for R in rows}
            values.extend(sum(v*amp[r] for r,v in vec.items()) for vec in inputs)
        T = rank(data[:len(contacts)])
        A = rank(data)
        if level==(2,2):
            solo = [r[-len(inputs):] for r in data]
            assert rank(solo)-rank(solo[:len(contacts)])==4
        print('L',L,'new sector',level,'cumulative copies',len(states),
              'contact rank',T,'projected rank',A,'survivors',A-T,flush=True)
        yield len(states),T,A
        minor.cache_clear()


if __name__=='__main__':
    expected = {0:[(2,0,2),(5,0,3),(8,0,3),(9,0,3),(31,6,10)],
                1:[(1,0,1),(12,1,3)],
                2:[(3,0,3),(20,8,12),(32,8,13)]}
    for spin,table in expected.items():
        assert list(run(spin))==table
    print("B09 verified: 45 -> 54 -> 59 -> 60.")
