"""Exact linear algebra for the bosonic, three filled Lambda level, p=1 problem.

The domain of every matrix consists of formal determinants of right-ordered
one-body operators B(d,r) = derivative^r after multiplication by z^(d+r).
Rows of 'image' span the dual of the actual polynomial image. No modulus
or floating point computation enters this module.
"""
from collections import defaultdict
from functools import cache, lru_cache
from itertools import combinations
from math import comb, gcd
from flint import fmpz_mat as Z

if not __debug__:
    raise SystemExit("Run Python without -O.")

def s(l):
    first = [-2, -1, -1][:l]
    return comb(l, 2) + sum(first) + sum(i//3 for i in range(l-3))

def sign(seq):
    return (-1)**sum(a>b for a,b in combinations(seq,2))

@cache
def labels(l,e):
    """All increasing labels with displacement sum delta_l + e."""
    if e<0:
        return ()
    base = sorted((a-r,r) for a in range(l//3+e+4) for r in range(3))
    def walk(i,start,rem):
        if i==l:
            if rem==0:
                yield ()
            return
        for m in range(start,len(base)):
            rest = rem - (base[m][0]-base[i][0])
            if rest<0:
                break
            for tail in walk(i+1,m+1,rest):
                yield (base[m],)+tail
    return tuple(walk(0,0,e))

@cache
def index(l,e):
    return {x:i for i,x in enumerate(labels(l,e))}

def size(l,e):
    return len(labels(l,e))

def empty(c):
    return Z(0,c)

def matrix(rows,c):
    return Z(rows) if rows else empty(c)

def unit(c):
    return Z([[int(i==j) for j in range(c)] for i in range(c)])

def stack(*args):
    c = args[0].ncols()
    assert all(m.ncols()==c for m in args)
    return matrix([r for m in args for r in m.tolist()],c)

def basis(m):
    """Rational row space, as primitive integer rows."""
    if not m.nrows():
        return m
    a,den,rk = m.rref()
    assert den
    if rk==m.ncols():
        return unit(rk)
    rows = a.tolist()[:rk]
    for i,row in enumerate(rows):
        h = gcd(*map(int,row))
        assert h
        if h>1:
            rows[i] = [v//h for v in row]
    return matrix(rows,m.ncols())

@lru_cache(maxsize=50000)
def power(seq,p):
    """Composition on the right with the p-th power sum."""
    ans = []
    for i,(d,r) in enumerate(seq):
        new = d+p,r
        j = i+1
        while j<len(seq) and seq[j]<new:
            j += 1
        if j==len(seq) or seq[j]!=new:
            u = seq[:i]+seq[i+1:j]+(new,)+seq[j:]
            ans.append((u,(-1)**(j-i-1)))
    return tuple(ans)

@lru_cache(maxsize=40000)
def multiplier(seq,q,c):
    """Right composition with the coefficient of t^c in prod_i(1-t*z_i)^q."""
    if c==0:
        return ((seq,1),)
    acc = defaultdict(int)
    for h in range(1,c+1):
        for prev,b in multiplier(seq,q,c-h):
            for u,a in power(prev,h):
                acc[u] -= q*a*b
    assert all(v%c==0 for v in acc.values())
    return tuple((u,v//c) for u,v in acc.items() if v)

def jet(row):
    """Coefficients of orders 0, 1, 2 for evaluation of B(d,r) at 1."""
    d,r = row
    a = d+r
    return ((1,0,0),(a,1,0),(a*(a-1),2*a,1))[r]

def minor3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
            -a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))

@lru_cache(maxsize=120)
def deletions(l,e,q,bound):
    """Laplace expansion on the last q columns, grouped by left excess."""
    m = l-q
    out = defaultdict(list)
    delta = s(m)-comb(m,2)
    total = s(l)-comb(l,2)+e
    for col,seq in enumerate(labels(l,e)):
        for slots in combinations(range(l),q):
            cost = total-sum(seq[i][0] for i in slots)-delta
            if cost>bound:
                continue
            assert cost>=0
            sg = (-1)**((sum(slots)-sum(range(m,l)))%2)
            if q==3:
                sg *= minor3(*(jet(seq[i]) for i in slots))
                if not sg:
                    continue
                r = None
            else:
                r = seq[slots[0]][1]
            left = tuple(a for i,a in enumerate(seq) if i not in slots)
            out[cost].append((col,left,r,sg))
    return out

@lru_cache(maxsize=150)
def cut(l,e,q,b):
    """Raw coefficient of Y^(s_l+e-s_(l-q)-b), putting q=1 or 3 variables at Y.

    For a triple the common scalar 12 is omitted. An exponent outside the
    actual range gives a matrix zero after passing to the polynomial image.
    """
    assert 0<q<=l and q in (1,3) and b>=0
    m = l-q
    rows = [[0]*size(l,e) for _ in labels(m,b)]
    idx = index(m,b)
    v = s(l)+e-s(m)-b
    for cost,terms in deletions(l,e,q,max(b,4)).items():
        if cost>b:
            continue
        for col,left,r,sg in terms:
            a = sg if q==3 else sg*(1,v+1,(v+1)*(v+2))[r]
            if a:
                for new,mult in multiplier(left,q,b-cost):
                    rows[idx[new]][col] += a*mult
    return matrix(rows,size(l,e))

def deriv(l,e):
    """Total derivative from excess e to e-1."""
    out = [[0]*size(l,e) for _ in labels(l,e-1)]
    dest = index(l,e-1)
    for i,seq in enumerate(labels(l,e)):
        for j,(d,r) in enumerate(seq):
            u = d-1,r
            if d+r and u not in seq:
                new = seq[:j]+(u,)+seq[j+1:]
                out[dest[tuple(sorted(new))]][i] += (d+r)*sign(new)
    return matrix(out,size(l,e))

def multiply_one(l):
    """Left multiplication by z_1+...+z_l, from excess 0 to 1."""
    out = [[0]*size(l,0) for _ in labels(l,1)]
    dest = index(l,1)
    for i,seq in enumerate(labels(l,0)):
        for j,(d,r) in enumerate(seq):
            for a,h in ((r,1),(r-1,-r)):
                u = d+1,a
                if h and u not in seq:
                    new = seq[:j]+(u,)+seq[j+1:]
                    out[dest[tuple(sorted(new))]][i] += h*sign(new)
    return matrix(out,size(l,0))

def gamma(l,e):
    """Constant at infinity after division by prod_i(Y-x_i)^4. Omits 12."""
    assert l>=4 and e in (0,1)
    a = cut(l,e,3,e)
    if e:
        return a + 4*multiply_one(l-3)*cut(l,e,3,0)
    return a

def block(k,j,e,q,b):
    """Read q identical variables, then all coefficients of the other variables."""
    assert (q==1 and k>0) or (q==3 and j>0)
    return image(k-int(q==1),j-int(q==3),b)*cut(k+3*j,e,q,b)

@cache
def center_top(k,j,e):
    """Row space for all nonnegative powers of the last normalized center."""
    l = k+3*j
    assert j>0
    if l==3:
        return basis(block(k,j,e,3,0))
    return basis(stack(*(block(k,j,e,3,b) for b in range(e+1))))

@cache
def image(k,j,e):
    """Exact row space of the evaluation with k free variables and j triples.

    If all selected rows vanish, the result is translation invariant.
    Its normalized version decays in each center. The highest power in a
    free coordinate is then at least ceil((2*d+j)/k). This detects all
    coefficients recursively, without forming the full monomial list.
    """
    l = k+3*j
    if l==0:
        return Z([[1]]) if e==0 else empty(0)
    n = size(l,e)
    if s(l)+e<0:
        return empty(n)
    a = center_top(k,j,e) if j else empty(n)
    if not k or a.nrows()==n:
        return a
    rows = [a]
    if e:
        rows.append(image(k,j,e-1)*deriv(l,e))
    d = s(l)+e-4*k*j-6*j*(j-1)
    amin = -((-(2*d+j))//k)
    stop = s(l)+e-4*j-amin-s(l-1)
    for b in range(stop+1):
        if l==1 and b>0:
            continue
        rows.append(block(k,j,e,1,b))
    return basis(stack(*rows))

