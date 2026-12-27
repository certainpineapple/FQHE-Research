"""Transition for reading the leading coefficients of a fused triple.
The basic determinant rows are d^r o z^a throughout.
"""
import os,time,sys
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
from form_rows import *
P=65521
if not __debug__:raise RuntimeError("assertions required")
assert all(P%i for i in range(2,257))

from itertools import permutations,combinations
from math import prod
from collections import Counter
import ward_rows as wr
def sg(p):return (-1)**sum(x>y for x,y in combinations(p,2))
def fall(n,k):return 1 if not k else n if k==1 else n*(n-1)
@lru_cache(None)
def vd3():
    r=defaultdict(int)
    for u in permutations(range(3)):
        for v in permutations(range(3)):
            r[tuple(a+b for a,b in zip(u,v))]+=sg(u)*sg(v)
    return tuple((x,v) for x,v in r.items() if v)
@lru_cache(None)
def triple(A,B,C):
    a,b,c=A[1],B[1],C[1]
    i,j,k=A[0],B[0],C[0]
    return sum(d*fall(a+x,i)*fall(b+y,j)*fall(c+z,k)
         *(b+y-j-a-x+i)*(c+z-k-a-x+i)*(c+z-k-b-y+j)
         for (x,y,z),d in vd3())//2
@lru_cache(None)
def parts(d,l=3):
    return tuple((x,y,d-x-y)for x in range(d//3+1)for y in range(x,(d-x)//2+1))
@lru_cache(None)
def scalar(T,p):
    return sum(triple(*((r,a-u)for (r,a),u in zip(T,x)))for x in set(permutations(p)))
@lru_cache(None)
def apply(T,part):
    if not part:return ((T,1),)
    if len(part)==1:return wedge3(T,part[0])
    R=defaultdict(int)
    for W,c in apply(T,part[:-1]):
        for b,d in wedge3(W,part[-1]):R[b]+=c*d
    return tuple(R.items())
def lift(n,e,cap):
    # append a fused triple to a state on n-3 rows
    m=n-3
    L=labels(n,e)
    J=[np.zeros((len(L),len(labels(m,h))),np.int64)for h in range(cap+1)]
    d0=delta(n)+e-delta(m)

    assert comb(n,3)*28*P<2**63
    for j,t in enumerate(L):
        a=[(r,a)for r,g in enumerate(t)for a in g]
        d=[x-r for r,x in a]
        for b,c,q,sign in candidates(d,d0-cap):
            E=d0-d[b]-d[c]-d[q]
            if E>cap:continue
            assert E>=0
            T=tuple((a[l][0],a[l][1]+2*m)for l in (b,c,q))
            if sum(r for r,x in T)<3:continue
            w=list(map(list,t))
            for i in (b,c,q):w[a[i][0]].remove(a[i][1])
            W=tuple(map(tuple,w))
            for h in range(E,cap+1):
                v=J[h][j];idx=idmap(m,h)
                for p in parts(h-E):
                    s=sign*scalar(T,p)
                    if s:
                        for z,y in apply(W,tuple(i for i in p if i)):
                            v[idx[z]]+=int((s*y)%P)
    return [x%P for x in J]
def ker_ward(n,e):
    R=wr.elim(x for t,x in wr.rows(n,e))
    v=len(labels(n,e))
    T=np.zeros((v,v-len(R)),np.int64)
    j=0
    for i in range(v):
        if i in R:
            for a,x in R[i].items():
                if a!=i:T[i]+=x*T[a]
            T[i]%=P
        else:T[i,j]=1;j+=1
    return T
def candidates(d,t):
    it=sorted(range(len(d)),key=d.__getitem__,reverse=True)
    for k,z in enumerate(it):
        if d[z]*3<t:break
        for i in range(k+1,len(d)):
            y=it[i]
            if d[z]+2*d[y]<t:break
            for x in it[i+1:]:
                if d[z]+d[y]+d[x]<t:break
                a,b,c=sorted([z,y,x])
                yield a,b,c,(-1)**((x+z+y-3*(len(d)-2))%2)

def raise1(m):
    # Multiplication by the first symmetric power sum, outside the derivatives.
    F=np.zeros((len(labels(m,5)),len(labels(m,6))),np.int64)
    ix=idmap(m,6)
    for j,t in enumerate(labels(m,5)):
        for r,z in enumerate(t):
            for a,x in enumerate(z):
                v,s=wr.update(t,r,a,r,x+1)
                if s:F[j,ix[v]]+=s
                if r:
                    v,s=wr.update(t,r,a,r-1,x)
                    if s:F[j,ix[v]]-=r*s
    return F%P
def product2(A,B):
    assert A.shape[1]==B.shape[0] and A.shape[1]*P**2+P<2**53
    assert np.max(A)<P and np.max(B)<P and min(np.min(A),np.min(B))>=0
    return (A.astype(np.float64)@B.astype(np.float64)).astype(np.int64)%P
def independent(A,p=P):
    # Full row rank by block elimination. Each pivot is an explicit nonzero
    # entry modulo p. Row updates during block factorization use int64.
    assert A.dtype==np.int64 and A.shape[0]<=A.shape[1] and A.min()>=0 and A.max()<P
    piv=[]
    while len(A):
        d=min(len(A),96)
        U=A[:d].copy()
        cols=[]
        for i in range(d):
            ix=np.flatnonzero(U[i])
            if not len(ix):raise ArithmeticError(('singular at row',len(piv)+i))
            j=ix[0];cols.append(j)
            u=U[i]*pow(int(U[i,j]),-1,p)%p
            U=(U-U[:,j:j+1]*u)%p
            U[i]=u
        assert np.array_equal(U[:,cols],np.eye(d))
        piv.extend(cols)
        if d==len(A):break
        rem=np.ones(A.shape[1],bool);rem[cols]=False
        C=product2(A[d:,cols],U[:,rem])
        A=(A[d:,rem]-C)%p
    return len(piv)
def check(n):
    t=time.perf_counter()
    M=lift(n,6,6)
    W=wr.elim(x for _,x in wr.rows(n,6))
    m=n-3
    G=ker_ward(m,6)
    A=product2(M[6],G)if G.shape[0]!=G.shape[1]else M[6]
    if n<=23:
        A=np.column_stack([A,product2(M[5],product2(raise1(m),G))])
    # The intersection of the two coordinate spaces is tested directly.
    for r in W.values():
        assert not np.any(sum((c*A[i]for i,c in r.items()))%P)
    keep=[j for j in range(len(A))if j not in W]
    r=independent(A[keep])
    assert r+len(W)==len(labels(n,6))
    print(n,len(A),len(W),r,round(time.perf_counter()-t,2),flush=True)
    apply.cache_clear();wedge3.cache_clear();wr.piece.cache_clear()
    labels.cache_clear();idmap.cache_clear();wedges.cache_clear()
def discharge():
    # All first twelve exponents must sum to 137. One starting label.
    exps={(137,):np.ones(1,dtype=np.int64)}
    prev={0:exps}
    assert sk(12)==137 and len(labels(12,0))==1
    for n in range(13,19):
        now={}
        for e in range(2 if n==18 else 4):
            T,J=shifts(n,e,3)
            U={}
            for f,v in prev.items():
                a=sk(n)+e-sk(n-1)-f
                for ids,L in v.items():
                    y=np.zeros(len(labels(n,e)),np.int64)
                    for j,i,c in T[f]:y[j]+=L[i]*int(c)
                    U[ids+(a,)]=y%P
            now[e]=U
        prev=now
    for e,Y in prev.items():
        A=np.array(list(Y.values())).T
        assert independent(A)==(1,9)[e]
        print('D18 prefix test',sk(18)+e,len(A),flush=True)
if __name__=='__main__':
    discharge()
    t0=time.perf_counter()
    for n in range(14,78,3):check(n)
    print('TRANSFER PASS seconds',round(time.perf_counter()-t0,2))

