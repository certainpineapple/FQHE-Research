"""Exact 3-electron pole restriction of the single-hole space."""
from itertools import combinations,permutations,product
from math import prod
from functools import cache
from collections import defaultdict
from charged_check import det
from readout import row

if not __debug__:
    raise SystemExit("Keep assertions enabled")

def sign(values):
    return (-1)**sum(x>y for i,x in enumerate(values) for y in values[i+1:])

def L(t,a):
    if a==1:return (t-2)*(t-3)//2
    if a==2:return -(t-1)*(t-3)
    if a==3:return (t-1)*(t-2)//2
    raise ValueError(a)

PERM=list(permutations(range(3)))
@cache
def K(rows):
    h=sum(j for j,a in rows)-3
    assert h in (0,1)
    u=0
    for ds in product(range(h+1),repeat=3):
        if sum(ds)!=h:continue
        for p,r,q in product(PERM,repeat=3):
            if any(r[i]+q[i]+ds[i]-rows[p[i]][0]!=i for i in range(3)):continue
            u+=sign(p)*sign(r)*sign(q)*prod(L(-i,rows[p[i]][1]) for i in range(3))
    return u*(-2)**h

def rowspec(spec):
    return tuple((j,int(a)) for j,group in enumerate(spec,-1) for a in group)

U=rowspec(('123','123','23','3',''))
top=[(1,tuple(a for a in U if a!=x)) for x in [(2,3)]]
w1=[(1,tuple(a for a in U if a!=x)) for x in [(1,2),(1,3)]]
w2=[(1,tuple(a for a in U if a!=x)) for x in [(0,1),(0,2),(0,3)]]
ext=[
    (-1,rowspec(('123','123','3','','2'))),
    (2,rowspec(('123','123','','23',''))),
    (2,rowspec(('123','13','23','2',''))),
    (2,rowspec(('123','23','12','3',''))),
    (-2,rowspec(('123','23','13','2',''))),
    (1,rowspec(('123','23','23','1',''))),
    (2,rowspec(('23','123','123','',''))),
]

def restrict(terms):
    out=defaultdict(int)
    for c,rows in terms:
        assert len(rows)==8 and tuple(sorted(rows))==rows
        for idx in combinations(range(len(rows)),3):
            left=tuple(rows[i] for i in idx)
            h=sum(j for j,a in left)-3
            if h<0:continue
            assert h<=1
            v=c*(-1)**(sum(idx)-3)*K(left)
            if not v:continue
            right=tuple(s for i,s in enumerate(rows) if i not in idx)
            if not h:
                out[right]+=v
            else:
                assert all((-1,a) in right for a in range(1,4))
                for i,(j,a) in enumerate(right):
                    t=right[:i]+((j+1,a),)+right[i+1:]
                    if len(set(t))<len(t):continue
                    out[tuple(sorted(t))]+=v*sign(t)
    return {a:c for a,c in out.items() if c}

def table(terms):
    cols=[restrict(t) for t in terms]
    keys=sorted(set().union(*cols))
    print('shape',len(keys),len(cols))
    M=[]
    for u in keys:
        a=[d.get(u,0) for d in cols]
        spec=tuple(''.join(str(b) for j,b in u if j==r) for r in range(-1,4))
        print(spec,a)
        M.append(a)
    piv=[]
    for i,row in enumerate(M):
        sub=[M[b] for b in piv]+[row]
        if any(det([[y[a] for a in ix] for y in sub]) for ix in combinations(range(len(cols)),len(sub))):
            piv.append(i)
        if len(piv)==len(cols):break
    print('pivots',piv,det([M[i] for i in piv]) if len(piv)==len(cols) else None)
    return M,piv

def derive_extra():
    # Formula Omega(X): normalized interpolation coordinates t=1,2,3.
    X=top[0][1]
    values=defaultdict(int)
    main=set(U)
    def take(rows,c):
        if len(set(rows))==len(rows):
            values[tuple(sorted(rows))]+=c*sign(rows)
    for i,(j,a) in enumerate(X):
        xi=list(X)
        xi[i]=(j+2,a)
        take(xi,j+2-a)
    for s,t in combinations(range(len(X)),2):
        xi=list(X)
        for i in (s,t):
            j,a=xi[i]
            xi[i]=(j+1,a)
        take(xi,2)
    extra={v:b for v,b in values.items() if b and not set(v)<=main}
    orig={v:b for v,b in values.items() if b and set(v)<=main}
    assert extra==dict((v,b) for b,v in ext)
    print("Exterior shifts outside C and ordinary corrections",len(extra),
          [(U.index(next(iter(main-set(v)))),b) for v,b in sorted(orig.items())])

ROWS8=[
  [(1,2,3,4,7,9,13,15),(1,2,4,5,6,10,11,15),(2,3,4,6,8,9,10,12)],
  [(0,2,3,4,7,11,13,15),(0,1,3,4,9,11,13,14),(0,1,2,6,7,11,12,16),
   (0,2,3,6,7,9,13,15),(0,2,4,6,7,8,13,15),(0,2,5,6,9,10,11,12),
   (1,2,3,5,7,8,13,16),(2,3,4,6,7,9,10,14),(0,3,4,5,7,8,13,15),
   (0,1,5,7,9,10,11,12),(0,3,4,6,7,10,12,13),(0,2,4,5,9,10,12,13)]
]

def eight():
    basis=[(d,r) for d in range(-2,3) for r in range(3) if d+r>=0]
    for e,rows in enumerate(ROWS8):
        cols=[c for c in combinations(range(len(basis)),8) if sum(basis[i][0] for i in c)==-2+e]
        assert len(rows)==len(cols)
        assert all(sum(x)==54+e and tuple(sorted(set(x)))==x for x in rows)
        M=[row(x,cols,basis,reverse_order=True) for x in rows]
        v=int(det(M))%65521
        assert v==(61339,33333)[e]
        print("Eight-electron coefficient minor",54+e,len(M),v)

def confluent():
    # Minimum formal shift costs for three, four and five columns.
    for k,t,l in ((3,3,1),(4,8,2),(5,16,3)):
        possible=[]
        for a in range(k+1):
            for b in range(k-a+1):
                c=k-a-b
                v=k*(k-1)+sum(s*(s-1)//2 for s in (a,b,c))-b-2*c
                if v<=t:possible.append((a,b,c,v))
        assert all(c>=l or (a,b,c)==(1,2,2) for a,b,c,v in possible)
        assert all(a<=1 and v==t for a,b,c,v in possible if c==l)
        print("Lowest costs at k =",k,possible)
    M=[]
    for x in [(0,1,2,5,8),(0,1,2,6,7)]:
        entries=[]
        for sizes in [(1,2,2),(1,1,3)]:
            basis=[(i-r,r) for r,n in enumerate(sizes) for i in range(n)]
            entries.append(row(x,[tuple(range(5))],basis,reverse_order=True)[0])
        M.append(entries)
    assert det(M)==2909088000
    print("Five-electron separation",M,int(det(M)))

if __name__=='__main__':
    derive_extra()
    eight()
    assert not restrict(top)
    for cols,expected in [([[t] for t in w1],1008),([[t] for t in w2]+[ext],199454400)]:
        M,pivots=table(cols)
        assert det([M[i] for i in pivots])==expected
    confluent()
    print("All checks passed.")

