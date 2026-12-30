"""Independent finite checks for JK14 (necessity) only. No source programs imported.
Run in this directory with python -B -X utf8 jk9_ranks.py > verify.log.
"""
from fractions import Fraction as F
from itertools import combinations,product,combinations_with_replacement as cwr
from collections import defaultdict,Counter
from math import comb,gcd,prod
from random import Random
from functools import lru_cache
from time import perf_counter
start=perf_counter()
def out(*args): print(*args,round(perf_counter()-start,3),'s',flush=True)
assert __debug__
def det(a):
    # Bareiss, no rational divisions
    a=[list(v) for v in a]
    n=len(a);d=1;s=1
    for j in range(n-1):
        if not a[j][j]:
            i=next((i for i in range(j+1,n) if a[i][j]),None)
            if i is None:return 0
            a[i],a[j]=a[j],a[i];s=-s
        for i in range(j+1,n):
            for l in range(j+1,n):
                a[i][l],rem=divmod(a[j][j]*a[i][l]-a[i][j]*a[j][l],d)
                assert not rem
        d=a[j][j]
    return s*a[-1][-1]
def confluent(roots,labels):
    # Independent coefficient determinant from Hasse derivative evaluation.
    f=[1]
    for v in roots:
        f=[x-v*y for x,y in zip([0]+f,f+[0])]
    rows=[];test=[]
    for v,m in Counter(roots).items():
        for j in range(m):
            def hasse(r):
                return [comb(i,j)*v**(i-j) if i>=j else 0 for i in range(r)]
            rows.append(hasse(len(roots)))
            vals=[]
            for h,b in labels:
                col=[0]*(h+b)+[c*comb(i,b+1) for i,c in enumerate(f) if i>=b+1]
                vals.append(sum(x*y for x,y in zip(col,hasse(len(col)))))
            test.append(vals)
    d,r=divmod(det(test),det(rows))
    assert r==0
    return d
def endpoint():
    T=[(-2,2),(-1,1),(-1,2),(0,0),(0,1),(0,2)]
    x=confluent((0,0,0,1,2,4),T)
    assert x==430080
    out('endpoint confluent determinant',x)
    for y in (1,2,-5):
        # coefficient rows 1,(z-y),(z-y)^2 at a triple
        m=confluent((y,y,y),[(0,0),(0,1),(0,2)])
        assert m==-9*y**3
    out('middle triple det -9*x^3 at 1,2,-5')
    # List 9 columns independently by a sorted 9-tuple of shifts.
    # Minimum first eight sum to -2, so shifts <=2.
    tags=[(a,b) for a in range(-2,3) for b in range(3) if a+b>=0]
    J=[T for T in combinations(tags,9) if sum(c[0] for c in T)==0]
    balanced=tuple(c for c in tags if c[0]+c[1]<3)
    assert len(J)==9 and balanced in J
    rng=Random(63287);mat=[]
    for _ in J:
        pts=rng.sample(range(-10,11),9)
        mat.append([confluent(pts,T) for T in J])
    z=det(mat)
    assert z!=0
    out('nine uncentered columns',len(J),'balanced index (0-based)',J.index(balanced),
        'exact det digits',len(str(abs(z))),'mod 1000003',z%1000003)
    assert det([[2+(i==j)+21*(j>0) for j in range(3)] for i in range(3)])==49
    for r in range(1,8): # polynomial degree/shell counts, residue classes of ceil
        n=3*r+4;N=3*n;b=(n+2)//3;u=n-2
        assert b*3==n+2 and N-b==u+n+2*b
        assert 9*(b-1)-u-n-2==u-1
        assert comb(N,2)+9*comb(b,2)+comb(u,2)+comb(n,2)-n-3*b==N*(4*n-4)//2
    # symbolic cancellation of the two local factors at offsets 0,1,t:
    # a polynomial of degree <=6 after clearing [t(t-1)]^2.
    for t in range(2,9):
        Z=[0,1,t];A=B=0
        for j,w in enumerate(Z):
            x,y=Z[:j]+Z[j+1:]
            dx=F(1,x-w)+F(1,x-y);dy=F(1,y-w)+F(1,y-x)
            A+=(y-x)*(dy-dx);B-=(y-x)**2*dx*dy
        assert A==B==9
    out('triple two contractions = 9, mixed powers determinant = 49')

def primitive(row):
    row={m:v for m,v in row.items() if v}
    if not row:return {}
    h=gcd(*row.values())
    return {m:v//h for m,v in row.items()} if h!=1 else row
def exact_reduce(v,E):
    v=primitive(v)
    # Lex greatest sorted factor list = lex smallest exponent vector
    while v and (x:=max(v)) in E:
        w=E[x];d=gcd(v[x],w[x]);a=w[x]//d;b=v[x]//d
        v={z:a*c for z,c in v.items()}
        for z,c in w.items():v[z]=v.get(z,0)-b*c
        v=primitive(v)
    return v
def insert_mod(v,E,p):
    while v:
        x=min(v)
        if x not in E:
            d=pow(v[x],-1,p)
            E[x]={i:(j*d)%p for i,j in v.items()}
            return True
        d=v[x]
        for i,j in E[x].items():
            a=(v.get(i,0)-d*j)%p
            if a:v[i]=a
            else:v.pop(i,None)
    return False

def lift(k):
    q=k-3;P=1000003
    C=tuple(product(range(q),range(3)))
    # Derive the linear matrix from shifted, truncated derivatives:
    # for each coefficient of f, retain only powers < q after cancelling
    # the degree-zero-in-e part by f''' / 6. Ignore higher-degree products.
    entries={}
    for j,b in C:
        for l in range(2,k+1):
            r=k-l-b+j
            if not 0<=r<q:continue
            c=comb(k-l,b)*comb(k,3)-comb(k,b)*comb(k-l,3)
            if c:entries[r,(j,b)]=(l,(-1)**l*c)
    @lru_cache(maxsize=None)
    def minor(cols):
        if not cols:return {():1}
        r=q-len(cols)
        v=defaultdict(int)
        for h,y in enumerate(cols):
            if (r,y) not in entries:continue
            x,a=entries[r,y]
            if h&1:a=-a
            for m,c in minor(cols[:h]+cols[h+1:]).items():
                v[tuple(sorted((x,)+m))]+=a*c
        return {m:c for m,c in v.items() if c}
    def flagged(cols):
        a=Counter(b for j,b in cols)
        return all(j<sum(a[b0] for b0 in range(b+1)) for j,b in cols)
    E={};flags=0
    for cols in combinations(C,q):
        if not flagged(cols):continue
        flags+=1
        v=exact_reduce(minor(cols),E)
        if v:E[max(v)]=v
    piv=set(E)
    assert flags==3**q
    assert all(tuple(sorted(m[1:]+(u,))) in piv for m in piv for u in range(m[0]+1,k+1))
    cap=max(sum(m)-2 for m in piv if m[0]==2)
    # Compute all unflagged q-minor leading parts over Z as well.
    raw={}
    for cols in combinations(C,q):
        d=minor(cols)
        assert not exact_reduce(d,E)
        raw[cols]=[(m,c%P) for m,c in d.items() if m in piv and c%P]
    minor.cache_clear()
    shadow={tuple(sorted((j,)+m)) for j in range(2,k+1) for m in piv}
    bound=Counter(j+sum(m) for j in range(2,k+1) for m in piv)
    bound.subtract(Counter(sum(m) for m in shadow))
    # No inversion of the selected row basis. Take the relation directly
    # in the tensor coordinates (linear variable, pivot monomial).
    # Any rank after this coordinate restriction is a true lower bound.
    ranks=defaultdict(dict)
    for cols in combinations(C,q+1):
        top=sum(k-b+j for j,b in cols)-comb(q,2)
        for r in range(q):
            t=top-r
            if not bound[t] or len(ranks[t])==bound[t]:continue
            v=defaultdict(int)
            for h,y in enumerate(cols):
                if (r,y) not in entries:continue
                d,c=entries[r,y]
                if h&1:c=-c
                for m,z in raw[cols[:h]+cols[h+1:]]:v[d,m]+=c*z
            insert_mod({m:c%P for m,c in v.items() if c%P},ranks[t],P)
    assert all(len(ranks[t])==r for t,r in bound.items())
    signature=(len(E),len(shadow),sum(map(len,ranks.values())),cap)
    assert signature=={5:(8,18,14,5),6:(21,53,52,12),7:(55,154,176,21),
                       8:(144,443,565,32),9:(377,1264,1752,45)}[k]
    out('k',k,'all q-leading minors over Z',len(raw),'flagged',flags,
        '(pivots,shadow,linear relation rank mod 1000003,cap)',signature)
    out('linear ranks by weight',sorted((t,r) for t,r in bound.items() if r))
if __name__=='__main__':
    endpoint()
    for k in range(5,10):lift(k)
    out("COMPLETE")
