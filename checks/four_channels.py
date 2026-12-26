"""Exact small polynomial checks for the reduced two-level Hamiltonian.
Python 3.10+, SymPy.  This checks local directions, not A01 or A05.
"""
from itertools import combinations
from math import comb, prod
from random import Random
from sympy import Matrix

if not __debug__:
    raise RuntimeError("Run without -O")

def bases(k, d, first=2):
    # Products of power sums of centered variables form a basis.
    if not d:
        yield ()
    for j in range(first,min(k,d)+1):
        for p in bases(k,d-j,j):
            yield (j,)+p

def truncated_product(f,g,c):
    return [sum(f[j]*g[i-j] for j in range(i+1)) for i in range(c)]

def sample(k, l, c, basis, rng):
    # z_i = a_i + b_i t. The first l points meet at 0.
    a=[0]*l+[rng.randrange(-6,7) for _ in range(k-l)]
    b=[rng.randrange(-6,7) for _ in range(l)]+[0]*(k-l)
    pts=[(k*x-sum(a),k*y-sum(b)) for x,y in zip(a,b)]
    P={j:[sum(comb(j,h)*x**(j-h)*y**h for x,y in pts) if h<=j else 0
           for h in range(c)] for j in range(2,k+1)}
    cols=[]
    for beta in basis:
        f=[1]+[0]*(c-1)
        for j in beta:
            f=truncated_product(f,P[j],c)
        cols.append(f)
    return list(zip(*cols))

def delta2(z):
    return prod((x-y)**2 for x,y in combinations(z,2))

def witness(z):
    k=len(z)
    # Normalization is immaterial. Use labeled choices of the last pair.
    return sum(delta2([x for i,x in enumerate(z) if i not in (a,b)])*
               (z[a]-z[b])**(2 if k==4 else 4)
               for a,b in combinations(range(k),2))

rng=Random(250433)
for k, stop, wanted in ((3,2,0),(4,6,4),(5,11,10)):
    ub=[]
    for d in range(stop):
        basis=list(bases(k,d))
        tests=[]
        for l, c in ((3,2),(4,6)):
            if l>=k:continue
            for _ in range(12):
                tests+=sample(k,l,c,basis,rng)
        rank=Matrix(tests).rank() if tests and basis else 0
        ub.append(len(basis)-rank)
    print('k =',k,'exact dimension upper bounds, d=0..'+str(stop-1),ub)
    assert ub==[int(d==wanted) for d in range(stop)]

for k in (4,5,6):
    # Minimal powers for a cluster meeting the two blocks in a+b points.
    orders={}
    for l in range(3,k+1):
        orders[l]=min(a*(a-1)+(2 if k==4 else 4)*comb(l-a,2)
                      for a in range(k-1) if 0<=l-a<=2)
    assert orders[3]>=2 and (k==4 or orders[4]>=6)
    # The lowest coefficients are sums of nonnegative products at real points.
    assert witness(list(range(k)))>0
    if k<6:assert witness([0,0,1,1]+([2] if k==5 else []))>0
    print('k =',k,'reduced cluster orders',orders)
    if k==6:
        assert orders[5]==10 and orders[6]==16
        for p in range(1,10):
            flux=5*p+1
            assert 5*(p-1)+6==flux
            assert 3*flux-(15*(p-1)+orders[6])==2
print('Local checks passed.')
