"""Level truncation at filling 3/7. No imports from the cutoff proof or from the other certificates.
Run python -B cutoff.py. Python 3.10+ and sympy. Output to stdout.
The normalized order is J,H,I,D throughout. The last three models use a
forward exterior algebra contraction. N=9 JK uses the entire homogeneous determinant.
"""
from itertools import combinations, product
from math import prod, comb, factorial
from functools import lru_cache
import sympy as sp

if not __debug__:
    raise RuntimeError("run without -O")
dvar = sp.Symbol("d")
models = "JHID"
a0 = (0,1,2,3,4,6)
a1 = (0,1,2,3,5,6)
first4 = (0,1,2,4)
head = ((-2,2),(-1,1),(-1,2),(0,0),(0,1),(0,2))
def three(j):
    return tuple((j,b) for b in range(3))
def pick2(u,v,b):
    return (u*(u-1),u*v,v*(v-1))[b]
def weight(d,key,c,x,y):
    h,b = c
    m = 3*d+8
    B = m+d
    v = h+b+x
    u = B+2-v
    w = pick2(u,v,b)
    if key in "HJ":
        return w
    total = pick2(u+m-y,v+y,b)
    if key == "D":
        return total
    # Homogeneous contractions: remove the two pure terms from the full Hessian.
    return (d+4)*w+(B+3)*(total-w-pick2(m-y,y,b))
def factors(pairs):
    a = [1]
    for u,v in pairs:
        a = [u*b+v*c for b,c in zip(a+[0],[0]+a)]
    return a
def vand(z):
    return prod(y-x for x,y in combinations(z,2))
def sign(ix):
    return (-1)**sum(i>j for i,j in combinations(ix,2))
def interpolate(values,start=0):
    s = 0
    p = 1
    while values:
        s += values[0]*p
        p = p*(dvar-start)
        start += 1
        values = [sp.Rational(v-u,1) for u,v in zip(values,values[1:])]
        # coefficients are finite differences divided by the factorial
        order = sp.degree(p,dvar)
        values = [v/order for v in values]
    return sp.factor(s)

def jk_all9(z,w,k):
    seq = []
    for scale in range(16*len(z)+1):
        pts = [(1,scale*t) for t in z]+[(t,1) for t in w]
        mat = []
        for i,(u,v) in enumerate(pts):
            coeff = factors([(-y,x) for j,(x,y) in enumerate(pts) if i!=j])
            row = []
            for a,b in product(range(3),repeat=2):
                val = 0
                for x,c in enumerate(coeff):
                    if 0 <= (j:=x+a-b) <= 8:
                        val += c*pick2(10-a-x,a+x,b)*u**(8-j)*v**j
                row.append(val)
            mat.append(row)
        seq.append(sp.Matrix(mat).det(method="domain-ge"))
    return sp.Poly(interpolate(seq),dvar).nth(k)

@lru_cache(None)
def available(n,mask):
    return [(i,1<<i,(-1)**((mask>>(i+1)).bit_count()))
            for i in range(n) if not (mask>>i)&1]

@lru_cache(1024)
def contraction(d,key,cs,xs,ys,z,reverse=False,remove=0):
    # remove a prescribed common power at each site for a middle block.
    n = len(z)
    if key=="J":
        assert xs==ys and not reverse
        matrix = []
        for i,t in enumerate(z):
            poly = factors([(-p,1) for j,p in enumerate(z) if j!=i])
            matrix.append([sum(g*weight(d,key,c,x,0)*t**(c[0]+x+xs[0]-remove)
                               for x,g in zip(xs,poly) if c[0]+x+xs[0]>=remove) for c in cs])
        return int(sp.Matrix(matrix).det())*(-1)**comb(n,2)
    A = {(0,0,0):1}
    for t in z:
        B = {}
        vals = {}
        for i,c in enumerate(cs):
            for j,x in enumerate(xs):
                for l,y in enumerate(ys):
                    k = x+y+c[0]-remove
                    if reverse:
                        k = 16-k
                    val = weight(d,key,c,x,y)
                    if val:
                        assert k >= 0
                        vals[i,j,l] = val*t**k
        for (ma,mb,mc),u in A.items():
            if u == 0: continue
            for i,ia,sa in available(n,ma):
                for j,ib,sb in available(n,mb):
                    for l,ic,sc in available(n,mc):
                        v = vals.get((i,j,l),0)
                        if v:
                            idx = (ma|ia,mb|ib,mc|ic)
                            B[idx] = B.get(idx,0)+u*v*sa*sb*sc
        A = B
    return A.get(((1<<n)-1,)*3,0)

def small9(key,z,w,k):
    if key=="J":
        return jk_all9(z,w,k)
    C = tuple(sorted((a-b,b) for a,b in product(range(3),repeat=2)))
    O = tuple(range(9))
    def splits(order,score,excess):
        r = len(z)
        for f in combinations(order,r):
            r0 = sum(map(score,f))-sum(map(score,order[:r]))
            if r0 <= excess:
                b = tuple(o for o in order if o not in f)
                yield f,b,r0,sign(f+b)
    rem = k-len(z)*(len(z)-1)+4
    ans = 0
    for (c,c1,i,si),(x,x1,j,sj),(y,y1,l,sl) in product(
        splits(C,lambda a:a[0],rem),splits(O,int,rem),splits(O,int,rem)):
        if i+j+l == rem:
            ans += si*sj*sl*contraction(0,key,c,x,y,z)*contraction(0,key,c1,x1,y1,w,True)
    return ans

def pieces(d,key):
    def block(c,start,z):
        xx = tuple(range(start,start+len(z)))
        return contraction(d,key,c,xx,xx,z)
    A,B = [block(head,0,z) for z in (a0,a1)]
    if d==1:
        C = head+three(1)+((2,0),(2,1),(3,0))
        G = 0
        for l,r in product(C[3:6],C[6:9]):
            left = C[:3]+(l,)
            right = (r,)+C[9:]
            mid = tuple(t for t in C if t not in left+right)
            G += sign(left+mid+right)*block(left,0,first4)*block(mid,4,(1,2,4,7))*block(right,8,(1,2,3,5))
        return A,B,A,G
    G = 0
    for t in three(0):
        left = head[:3]+(t,)
        right = tuple(c for c in three(0) if c!=t)+three(1)
        G += sign(left+right)*block(left,0,first4)*block(right,4,(1,2,3,4,6))
    return A,B,middle(d,key,1),G
def middle(d,key,h):
    xs = tuple(range(3*h+3,3*h+6))
    return contraction(d,key,three(h),xs,xs,(1,2,3),False,7*h+6)
def normal(vals):
    a,b,m,g = map(sp.sympify,vals)
    x = sp.cancel(b/a)
    return [1,x,x*x,sp.cancel(g/(a*m))]
def definite(pol):
    c = sp.Poly(pol,dvar).all_coeffs()
    assert all(s*c[0]>0 for s in c)
    return len(c)
def run():
    probes = [(first4,(0,1,2,3,4),8),(first4,(0,1,2,3,5),8),
              (first4,(0,1,2,3,5),9),((0,1,3),a0,3)]
    mat = []
    for key in models:
        v = [sp.Rational(small9(key,z,w,k),(vand(z)*vand(w))**2) for z,w,k in probes]
        mat.append([x/v[0] for x in v])
        print('9',key,mat[-1],flush=True)
    det9 = sp.Matrix(mat).det()
    print("N=9",det9,flush=True)
    assert det9 == sp.Rational(578337429314064623884416,4899138847843173103515625)
    det12 = sp.Matrix([normal(pieces(1,key)) for key in models]).det()
    print("N=12",det12,flush=True)
    assert det12 == sp.Rational(303694952353387774377925143587479517860263798246144000000000000,52107737296204019818816804321)
    rows = []
    for key in models:
        e = int(key=="I")
        deg = (4+6*e,4+6*e,3+3*e,7+9*e)
        # Interpolate from negative d. These are polynomial evaluations, not shells.
        data = [pieces(d,key) for d in range(-max(deg)-1,0)]
        fs = [interpolate(list(col),-len(data)) for col in zip(*data)]
        assert all(sp.degree(f,dvar)<=k for f,k in zip(fs,deg))
        assert [f.subs(dvar,5) for f in fs] == list(pieces(5,key))
        # Middle block after monomial removal has bidegrees <=6 in d and h
        # (<=9 for I). A rectangular integer grid proves independence of h.
        for d,h in product(range(6+3*e+1),repeat=2):
            assert middle(d,key,h)==fs[2].subs(dvar,d)
        definite(fs[0]); definite(fs[2])
        print(key,'A,B,M,G =',fs,flush=True)
        rows.append(normal(fs))
    det = sp.factor(sp.Matrix(rows).det(method="domain-ge"))
    print('N>=15 det =',det)
    num,den = sp.fraction(det)
    assert definite(num)==8 and definite(den)==8
    print('PASS: N=9, N=12 and the full polynomial identity for d>=2.')
if __name__=="__main__":
    run()
