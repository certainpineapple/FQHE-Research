"""Five residual electrons, partial fractions in decaying centers."""
from collections import defaultdict
import numpy as np
from itertools import combinations, product, permutations, combinations_with_replacement as cm, groupby, accumulate
from functools import lru_cache
from math import prod,comb
# universal lower orders, compacted if at least one center is involved
def q(i,l):
    if l==0:return (0,0,0,2,4,8)[i]
    return (0,-2,-2,-1,2,7 if l==1 else 8)[i]
import verify as v
P=v.P
orders=(0,1,2,2)
slots=(0,1,1,2)
def cp(x,i):return x[:i]+(x[i]-1,)+x[i+1:]
def rawker(rows,n):
    rows=sorted([r for r in rows if r],key=lambda r:(r[-1][0],len(r)))
    if not rows:return np.eye(n,dtype=np.int64)
    a=np.array([0,*accumulate(map(len,rows))],np.int32)
    b=np.array([x for r in rows for x in r],np.int32)
    v.lib.setup(n)
    k=n-v.lib.ranker(len(rows),a,b[:,0].copy(),b[:,1].copy())
    X=np.zeros((n,k),np.int32)
    if k:v.lib.solve(k,X)
    X=X.astype(np.int64)
    v.lib.setup(0)
    for i in range(0,k,8):
        assert not np.any(np.add.reduceat(X[b[:,0],i:i+8]*b[:,1,None],a[:-1],axis=0)%P)
    return X
def arrays(u,d):
    k=len(u);w=tuple(orders[r]for r in u);z=tuple(slots[r]for r in u)
    W=sum(w);j=sum(z)
    deg=d+20-3*W
    cap=[13-W-(0,1,3,2)[t]for t in u]
    # equivalent subsets can be tested by first/last r entries of each orbit
    groups=[list(h+0 for h in g) for _,g in groupby(range(k),key=lambda i:u[i])]
    lo=[];hi=[]
    for counts in product(*(range(len(g)+1) for g in groups)):
        I=tuple(s for g,c in zip(groups,counts) for s in g[:c])
        H=tuple(s for g,c in zip(groups,counts) for s in g[len(g)-c:])
        i=len(I);L=sum(z[r] for r in I);V=sum(w[r]for r in I)
        l=i*(i-1)+(2-i)*V+q(i,L)
        h=i*(12-i-W)+L+(i-3)*V-q(i,1+L)
        if i and i!=k:
            if l>0:lo.append((I,l))
            if h<deg:hi.append((H,h))
    def step(a,r):
        p=len(a)
        if p==k:
            if r==0 and all(sum(a[i]for i in I)>=l for I,l in lo) and all(sum(a[i]for i in I)<=h for I,h in hi):yield a
            return
        left=a[-1]if p and u[p-1]==u[p]else 0
        for b in range(max(left,r-sum(cap[p+1:])),min(r,cap[p])+1):yield from step(a+(b,),r-b)
    B=list(step((),deg))
    M=defaultdict(list)
    for j,a in enumerate(B):
        for g in groups:
            for i in g:
                if not a[i] or (i>g[0] and a[i]==a[i-1]):continue
                b=cp(a,i)
                M[b].append((j,a[i]*sum(b[t]==b[i]for t in g)))
    X=rawker(M.values(),len(B))
    return B,X
def configs(j):
    return [u for u in cm(range(4),5) if sum(slots[i]for i in u)==j]
from cert15 import null 
def reg(u,B,X):
    if u[1]:return X
    R=defaultdict(int)
    for b,x in zip(B,X):
        for c in set(permutations(b[:u.count(0)])):
            if c[2:]==tuple(sorted(c[2:])):
                R[(sum(c[:2]),)+c[2:]+b[len(c):]]+=x
    return X@null(np.array(list(R.values()))%P)%P
def expand(u,B,X):
    groups=[list(g) for _,g in groupby(range(5),key=lambda i:u[i])]
    rows=[];idx=[]
    for i,b in enumerate(B):
        if not X[i].any():continue
        for w in product(*(sorted(set(permutations(tuple(b[r] for r in g)))) for g in groups)):
            rows.append(sum(w,()))
            idx.append(i)
    return np.array([u]+rows,np.int32),X[idx].copy()

