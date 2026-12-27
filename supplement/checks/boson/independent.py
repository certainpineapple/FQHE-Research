"""Check the coefficient recursions by expanding the two alternants directly."""
from collections import Counter, defaultdict
from itertools import combinations, permutations
from functools import cache
from math import comb, factorial, prod
from jets import Z, labels, image, s, cut, jet, size, gamma, sign, deriv

def exact_monomials(rows):
    # One commuting variable per output power x, followed by the multiplicity
    # factorial. This computes a single ordered coefficient for each partition.
    n = len(rows)
    ans = defaultdict(int)
    for p in permutations(range(n)):
        val = sign(p)
        exps = []
        for (d,r),b in zip(rows,p):
            x = b+d
            val *= (1,x+1,(x+1)*(x+2))[r]
            if not val:
                break
            exps.append(x)
        if val:
            ans[tuple(sorted(exps))] += val
    return {mu:v*prod(factorial(m) for m in Counter(mu).values())
            for mu,v in ans.items() if v}

@cache
def terms(l,e):
    return [exact_monomials(seq) for seq in labels(l,e)]

def restrict(poly,q):
    ans = defaultdict(int)
    for mu,c in poly.items():
        for tail in {tuple(mu[i] for i in t) for t in combinations(range(len(mu)),q)}:
            left = list(mu)
            for a in tail:
                left.remove(a)
            mult = factorial(q)//prod(factorial(m) for m in Counter(tail).values())
            ans[sum(tail),tuple(left)] += c*mult
    return {key:v for key,v in ans.items() if v}

def lincomb(l,e,coeff):
    ans = defaultdict(int)
    for a,poly in zip(coeff,terms(l,e),strict=True):
        if a:
            for x,v in poly.items():
                ans[x] += int(a)*v
    return {x:v for x,v in ans.items() if v}

def total(poly):
    # Keep the output partition sorted, multiply by the number of slots
    # which could have been differentiated in this way.
    ans = defaultdict(int)
    for mu,v in poly.items():
        for a in set(mu)-{0}:
            z = list(mu)
            z.remove(a)
            z.append(a-1)
            ans[tuple(sorted(z))] += v*a*z.count(a-1)
    return {m:v for m,v in ans.items() if v}

def left_one(poly):
    ans = defaultdict(int)
    for mu,v in poly.items():
        for a in set(mu):
            z = list(mu)
            z.remove(a)
            z.append(a+1)
            ans[tuple(sorted(z))] += v*z.count(a+1)
    return ans

def direct():
    seen = 0
    for l in range(3,8):
        for e in range(4 if l<7 else 3):
            p = terms(l,e)
            keys = sorted(set().union(*(set(x) for x in p)))
            r = Z([[x.get(u,0) for x in p] for u in keys]).rank() if keys else 0
            assert r==image(l,0,e).nrows()
            if e:
                for src,col in zip(p,deriv(l,e).transpose().tolist(),strict=True):
                    assert total(src)==lincomb(l,e-1,col)
            for q in (1,3):
                raw = [restrict(x,q) for x in p]
                m = l-q
                for b in (range(5) if m else [0]):
                    y = s(l)+e-s(m)-b
                    target = cut(l,e,q,b).transpose().tolist()
                    for src,col in zip(raw,target,strict=True):
                        got = lincomb(m,b,col)
                        want = {z:c for (u,z),c in src.items() if y==u}
                        assert want=={z:v*(12 if q==3 else 1) for z,v in got.items()}
                        seen += 1
                if q==3 and e<=1 and l>=4:
                    for src,col in zip(raw,gamma(l,e).transpose().tolist(),strict=True):
                        c0 = {z:c for (u,z),c in src.items() if u==4*m}
                        c1 = {z:c for (u,z),c in src.items() if u==4*m+1}
                        for z,v in left_one(c1).items():
                            c0[z] = c0.get(z,0)+4*v
                        assert {z:c for z,c in c0.items() if c}=={
                            z:12*v for z,v in lincomb(m,e,col).items()}
    print('Direct polynomial comparisons:',seen,flush=True)

def fast_minor(seq,out,q,v):
    # A different formula. Use Cauchy-Binet with a single augmented determinant.
    a = []
    for d,r in seq:
        y = [(-1)**(u-d)*comb(q,u-d) if p==r and 0<=u-d<=q else 0 for u,p in out]
        if q==1:
            y.append(prod(v+i for i in range(1,r+1)))
        else:
            y.extend(jet((d,r)))
        a.append(y)
    return Z(a).det()

def minors():
    checked = 0
    for l,e,q,b in ((9,1,1,1),(12,1,3,1),(14,1,3,0),(15,1,3,1),
                    (11,3,1,3),(12,4,1,3),(13,3,3,3),(15,4,3,4),
                    (18,4,3,4),(20,3,3,3)):
        x = cut(l,e,q,b)
        v = s(l)+e-s(l-q)-b
        for i,out in enumerate(labels(l-q,b)):
            for j,seq in enumerate(labels(l,e)):
                if x.nrows()*x.ncols()>2000 and (23*i+13*j)%23 not in (0,1) and (37*i+17*j)%29:
                    continue
                assert fast_minor(seq,out,q,v)==x[i,j],(l,e,q,b,i,j)
                checked += 1
    print('Independent single determinants:',checked,flush=True)

def special():
    # (a,r) in lexicographic order, with spherical weights.
    target = (0,0,0,2,4,6,8,8,8)
    @cache
    def rec(cols,mu):
        if not cols:
            return 1
        a,r = divmod(9-len(cols),3)
        v = 0
        for j,b in enumerate(cols):
            x = b+a-r
            if x in mu:
                h = mu.index(x)
                w = ((9-x)*(10-x),(x+1)*(9-x),(x+1)*(x+2))[r]
                v += (-1)**j*w*rec(cols[:j]+cols[j+1:],mu[:h]+mu[h+1:])
        return v
    coeff = rec(tuple(range(9)),target)
    assert coeff==-2698629120
    print('Physical determinant coefficient for N=9:',coeff,flush=True)

if __name__=='__main__':
    special()
    direct()
    minors()
    print('Independent checks passed.')
