"""Exact rational tests of the finite-window Laughlin support theorem.
Convention: Slater monomials with polynomial coefficients (no single-particle norms).
The diagonal change of basis restores the sphere weights in the note.
"""
from math import comb,prod
from functools import cache
from itertools import combinations
from collections import defaultdict,Counter
from sympy import SparseMatrix
from edge_ideal import annih,sign,groups

def delta(I):
    return prod(y-x for x,y in combinations(I,2))

def lower(r,l):
    # Full (r-1)-body annihilators suffice to test the new directions at a=r.
    # For the explicit 1/5 Hamiltonian use only the analytic pair terms.
    if r==2:return {}
    if r!=3:return annih(2*r-1,l,r-1)
    A=defaultdict(list)
    P=groups(l,2)
    for K in range(1,l):
        for d in (1,3):
            A[K].append({T:(T[1]-T[0])**d for T in P[K]})
    A[l].append({T:delta(T)*(delta(T)**2-l*l) for T in P[l]})
    return A

def top(r,l):
    # K = r(l-1) - binom(r,2) - t, t = u+1,...,2u+2.
    u=l-1-r*(r-1)
    B=r*(l-1)-comb(r,2)
    R=groups(l,r)
    return {K:[{I:delta(I) for I in R[K]}] for K in range(B-2*u-2,B-u)}

@cache
def slots(l,k):
    return groups(l,k)
def matrix(l,a,j,D,Q,cols):
    if a<j:return []
    rows=[]
    for K,R in Q.items():
        for T in slots(l,a-j).get(D-K,()):
            for F in R:
                v={}
                for I,c in F.items():
                    if not set(T).isdisjoint(I):continue
                    p=I+T
                    v[cols[tuple(sorted(p))]]=sign(p)*c
                if v:rows.append(v)
    return rows
def rank(R,c):
    return SparseMatrix(len(R),c,{(i,j):v for i,row in enumerate(R) for j,v in row.items()}).to_DM().rank() if R else 0
def expected(r,l,a):
    width=l-1-r*(a-1)
    if width<0:return Counter()
    return Counter(sum(I)+(2*r-2)*comb(a,2) for I in combinations(range(a+width),a))
def check(r,l):
    L=lower(r,l)
    R=top(r,l)
    q=1+(l-1)//r
    blocks=0
    # Compare the explicit r-body operators with a direct Delta^(2r-1) expansion.
    full=annih(2*r-1,l,r)
    allQ=slots(l,r)
    for D,rels in R.items():
        cols={v:i for i,v in enumerate(allQ[D])}
        A=matrix(l,r,r,D,full,cols)
        B=matrix(l,r,r,D,R,cols)
        assert rank(A+B,len(cols))==len(A),(r,l,D,'row membership')
    for a in range(2 if r<=3 else r,min(q+1,l)+1):
        exp=expected(r,l,a)
        for D,S in slots(l,a).items():
            cols={v:i for i,v in enumerate(S)}
            A=matrix(l,a,r-1,D,L,cols)
            if a==r:
                extra=len(S)-rank(A,len(S))-exp[D]
                assert extra==int(D in R),(r,l,a,D,'extra',extra)
            B=matrix(l,a,r,D,R,cols)
            got=len(S)-rank(A+B,len(S))
            assert got==exp[D],(r,l,a,D,got,exp[D])
            blocks+=1
    print('m=%d, ell=%d, new=%d, K=%s, blocks=%d'%(2*r-1,l,len(R),str((min(R),max(R))) if R else '-',blocks),flush=True)
    slots.cache_clear()
    annih.cache_clear()
if __name__=='__main__':
    for r,lo,hi in [(2,2,12),(3,4,15),(4,9,18)]:
        for l in range(lo,hi+1):check(r,l)
