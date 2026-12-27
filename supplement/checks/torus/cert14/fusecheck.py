"""Recompute the small-size part of fusion.py at a second prime.
Fused coefficients use a Taylor coefficient at y=1, not an orbital Vandermonde.
Other rows use crosscheck's band minors.  Relation rows are appended, not
projected away.  Needs Python and NumPy; no compiler.
"""
import crosscheck as cc
from form_rows import labels,idmap
import ward_rows as wr
from math import factorial,comb,prod
from itertools import permutations,product,combinations
from functools import lru_cache
from collections import defaultdict
import numpy as np
if not __debug__:raise RuntimeError("assertions required")
P=cc.q
def sign(x):return (-1)**sum(a>b for a,b in combinations(x,2))
@lru_cache(None)
def kernel(r):
    # coefficient [v1^0 v2^1 v3^2] after internal differentiation at 1+v
    wd=defaultdict(int)
    for x in permutations(range(3)):
        for y in permutations(range(3)):
            for t in permutations(range(3)):
                k=tuple(a+b-c-d for a,b,c,d in zip(r,t,x,y))
                if min(k)<0:continue
                wd[k]+=sign(x)*sign(y)*sign(t)*prod(factorial(a+b)//factorial(b)
                                                  for a,b in zip(r,t))
    return [(k,w)for k,w in wd.items() if w]
@lru_cache(None)
def fused(r,a):
    assert min(a)>=0
    return sum(w*prod(comb(z,x)for z,x in zip(a,k)) for k,w in kernel(r))
assert fused((0,1,2),(19,21,27))==132
assert fused((1,1,1),(17,22,33))==0

@lru_cache(None)
def trips(s):
    A=defaultdict(list)
    for a in range(s+1):
        for b in range(s-a+1):
            x=(a,b,s-a-b)
            A[tuple(sorted(t for t in x if t))].append(x)
    return A
@lru_cache(None)
def expansion(t,steps):
    if not steps:return ((t,1),)
    H=defaultdict(int)
    for w,v in cc.expand(t,steps[0]):
        for nxt,x in expansion(w,steps[1:]):H[nxt]+=v*x
    return tuple(H.items())
def transfer(n):
    m=n-3
    A={h:np.zeros((len(labels(n,6)),len(labels(m,h))),np.int64)for h in [5,6]}
    for ix,t in enumerate(labels(n,6)):
        raw=[(r,z)for r,s in enumerate(t)for z in s]
        diff=[z-r for r,z in raw]
        dmax=sum(sorted(diff)[-2:])
        O=cc.base(n)+6-cc.base(m)-6*m-6
        # O = delta(n)+6-delta(m)
        for I in combinations([i for i,x in enumerate(diff) if x+dmax>=O-6],3):
            e=O-sum(diff[i]for i in I)
            if e>6:continue
            assert e>=0
            r=tuple(raw[i][0]for i in I)
            if not kernel(r):continue
            a=tuple(raw[i][1]+2*m for i in I)
            b=tuple(tuple(z for i,(h,z)in enumerate(raw)if h==k and i not in I)
                    for k in range(3))
            sg=sign(tuple(x for x in range(n)if x not in I)+I)
            for h in [5,6]:
                if h<e:continue
                for steps,IJK in trips(h-e).items():
                    w=sum(fused(r,tuple(y-u for y,u in zip(a,shift)))for shift in IJK)
                    if not w:continue
                    for z,v in expansion(b,steps):
                        j=idmap(m,h)[z]
                        A[h][ix,j]+=sg*w*v%P
    assert comb(n,3)*28*P<2**63
    expansion.cache_clear();cc.expand.cache_clear()
    return A[5]%P,A[6]%P

def times_center(n):
    Q=labels(n,5)
    out=np.zeros((len(Q),len(labels(n,6))),np.int64)
    index=idmap(n,6)
    for i,t in enumerate(Q):
        u=[(r,z)for r,Z in enumerate(t)for z in Z]
        for j,(r,z)in enumerate(u):
            for x,v in [((r,z+1),1),((r-1,z),-r)]:
                if not v or x in u:continue
                a=u.copy();a[j]=x
                b=tuple(tuple(z for r,z in sorted(a)if r==s)for s in range(3))
                out[i,index[b]]+=v*sign(a)
    return out%P
def relation(n):
    w=wr.elim((c for _,c in wr.rows(n,6)),P)
    R=np.zeros((len(w),len(labels(n,6))),np.int64)
    for j,row in enumerate(w.values()):
        for i,v in row.items():R[j,i]=v
    return R,[i for i in range(R.shape[1])if i not in w]
def multiply(A,B,p):
    assert A.shape[1]==len(B) and (p-1)**2*len(B)<2**53
    assert min(A.min(),B.min())>=0 and max(A.max(),B.max())<p
    return (A.astype(float)@B.astype(float)).astype(np.int64)%p
def check_full(A,p):
    # Scan successive panels of rows from the bottom. Normalize a pivot in a
    # previously unused column, then remove its contribution in the complement.
    assert A.shape[0]<=A.shape[1]
    sizes=[]
    while len(A):
        h=min(80,len(A))
        M=A[-h:].copy()
        sel=[]
        for i in range(h-1,-1,-1):
            v=np.flatnonzero(M[i,:])
            if len(v)==0:raise ValueError(('dependent',len(A),i))
            j=v[-1];sel.append(j)
            u=pow(int(M[i,j]),-1,p)
            M[i]=M[i]*u%p
            f=M[:,j].copy();f[i]=0
            M[:]=(M-f[:,None]*M[i:i+1])%p
        J=sel[::-1]
        assert np.array_equal(M[:,J],np.eye(h))
        sizes.append(h)
        if h==len(A):break
        L=np.ones(A.shape[1],bool);L[J]=False
        A=(A[:-h,L]-multiply(A[:-h,J],M[:,L],p))%p
    return sum(sizes)

def verify(n):
    cc.msg('begin',n)
    m=n-3
    a,b=transfer(n)
    if n==26:
        # Check the mod-7 diagonal blocks in the stable case via a second,
        # direct computation below. Here the determinant is modulo 131071.
        assert b.shape==(1362,1362) and check_full(b,P)==1362
        cc.msg('n=26 full rank',P)
        return
    G=multiply(a,times_center(m),P)
    W,keep=relation(n)
    H,_=relation(m)
    A=np.vstack([np.column_stack([b[keep],G[keep]]),np.kron(np.eye(2,dtype=np.int64),H)])
    assert len(keep)=={14:1277,17:1341,20:1360,23:1362}[n]
    rank=check_full(A,P)
    assert rank==len(keep)+2*len(H)
    cc.msg('prime',P,n,'joint rank',rank,'prior relations',len(H),'quotient',rank-2*len(H))
def stable():
    # Read the formal transition modulo 7 directly using the same alt transfer.
    global P
    P=7
    a,b=transfer(26)
    c=[tuple(map(len,t)) for t in labels(23,6)]
    for i,t in enumerate(labels(26,6)):
        assert all(g and g[0]==0 for g in t)
        base=tuple(tuple(z-1 for z in g[1:])for g in t)
        lead=idmap(23,6)[base]
        J=np.flatnonzero(b[i])
        assert lead in J and int(b[i,lead]) in (132%7,-132%7)
        for j in J:
            if j!=lead:assert c[j][1]+2*c[j][2]<c[lead][1]+2*c[lead][2]
    cc.msg('all n=26 stable blocks modulo seven verified')
    P=cc.q
def d18():
    X={0:np.ones((1,1),np.int64)}
    for n in range(13,19):
        Y={}
        for e in range(2 if n==18 else 4):
            edges=cc.edges(n,e,X)
            L=[]
            for h,V in X.items():
                H=np.zeros((len(V),len(labels(n,e))),np.int64)
                for j,i,c in edges[h]:
                    H[:,j]=(H[:,j]+c*V[:,i])%P
                L.append(H)
            Y[e]=np.vstack(L)
        X=Y
    for e,V in X.items():
        assert check_full(V.T,P)==[1,9][e]
        cc.msg('prefix test D18',e,len(V.T))
if __name__=='__main__':
    d18()
    for n in [14,17,20,23,26]:verify(n)
    stable()
    cc.msg('FUSION SECOND PASS')

