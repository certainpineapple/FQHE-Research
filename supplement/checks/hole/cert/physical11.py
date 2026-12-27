"""Independent N=11 check by projecting the spherical monomials themselves.

No local rank tables, formal contractions, derivative matrices or cached
wave functions enter the calculation. The general proof does not use this.
"""
from itertools import combinations
from functools import lru_cache
from math import comb,prod,factorial
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from cf_coefficients import terms
N=11
T=20
F=21
mu=1
W=factorial(7)
def fall(t,k):
    return prod(t-i for i in range(k))
@lru_cache(None)
def weight(d,r,b):
    if b<0 or b>T:return 0
    s=d+r
    # Repeated v du - bar(u) dbar(v), followed by the two homogeneous
    # derivatives of order c and r-c. The same W rescales every row.
    value=0
    for c in range(max(0,s-(mu+r)),min(s,r)+1):
        a=s-c
        val=(-1)**c*comb(s,c)*fall(mu+r,a)*fall(r,c)
        value+=val*fall(T-b+mu+r-a,c)*fall(b+a,r-c)
    den=fall(mu+2*r,s)
    assert W%den==0
    if not 0<=b+d<=F:assert not value
    return (W//den)*value
def configs():
    filled=[(s-r,r)for r in range(3) for s in range(mu+2*r+1)]
    for r in range(3):
        rows=filled.copy()
        rows.remove((1,r))
        yield rows,1
    for i,j,p,a,w in terms(4):
        rows=filled.copy()
        rows.remove((i-2,2))
        rows.remove((j-2,2))
        rows.append((p-3,3))
        yield rows,a
def parity(v):return (-1)**sum(x>y for x,y in combinations(v,2))
def evaluate(b):
    assert len(b)==N and sum(b)==115 and set(b)<=set(range(F+1))
    @lru_cache(None)
    def rec(rows,A,B):
        if not rows:return 1
        h=N-len(rows)
        delta=0
        for j,((d,_),a,c) in enumerate(zip(rows,A,B)):
            delta+=d+a+c-b[h+j]
            if delta>0:return 0
        ans=0
        for i,(d,r) in enumerate(rows):
            e=b[h]-d
            w=weight(d,r,e)
            if not w:continue
            tail=rows[:i]+rows[i+1:]
            for j,a in enumerate(A):
                c=e-a
                if c not in B:continue
                k=B.index(c)
                u=A[:j]+A[j+1:]
                v=B[:k]+B[k+1:]
                if v<u:u,v=v,u
                ans+=(-1 if (i+j+k)%2 else 1)*w*rec(tail,u,v)
        return ans
    a=tuple(range(N))
    L=[parity(s)*c*rec(tuple(sorted(s)),a,a) for s,c in configs()]
    assert len(L)==17
    rec.cache_clear()
    return L[:3]+[sum(L[3:])]
def run():
    from sympy import Matrix
    table=[]
    for b in [
        (0,1,2,5,8,10,13,16,19,20,21),
        (0,1,2,5,8,10,14,15,19,20,21),
        (0,1,2,5,8,11,12,16,19,20,21),
        (0,1,2,5,8,11,13,16,18,20,21),
    ]:
        v=evaluate(b)
        table.append(v)
        print(b,[x%65521 for x in v],flush=True)
    M=Matrix(table)
    assert M.det()%65521==21712 and M.rank()==4
    print('Raw spherical projection, determinant mod 65521 =',M.det()%65521)
if __name__=='__main__':run()
