"""Independent characteristic-zero checks for nonzero A_7,A_8.
Only needs python-flint (and stdlib)."""
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb,gcd
from time import perf_counter
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent/'lib'))
from flint import fmpz_mat
from counts import forms,M
from readout import row


@cache
def mons(k,d,first=2):
    if not d:
        return [()]
    return [(i,)+m for i in range(first,min(d,k)+1) for m in mons(k,d-i,i)]


@cache
def schur(k,cols):
    """Schur polynomial after e_1=0, using dual Jacobi-Trudi."""
    # Elementary determinant with row i using index c_i-i+j.
    n=len(cols)
    if not n:
        return {():1}
    S={0:{():1}}
    for i,c in enumerate(cols):
        W=defaultdict(lambda:defaultdict(int))
        for mask,p in S.items():
            for j in range(n):
                if mask>>j&1:
                    continue
                a=c-i+j
                if a<0 or a==1 or a>k:
                    continue
                s=(-1)**((mask>>j).bit_count())
                z=W[mask | (1<<j)]
                for m,t in p.items():
                    w=tuple(sorted(m+(a,))) if a else m
                    z[w]+=s*t
        S=W
    return S[(1<<n)-1]


def actual(k,d):
    """Spanning rows of the lowest centered disk degree from the exact jets."""
    t=d+M(k)
    basis,columns=forms(k,t)
    # Every single-electron exponent is at most t-s_{k-1} by slicing.
    m=k-1
    bound=t-(7*m*m-15*m-6+2*int(m%3!=0))//6
    G=defaultdict(lambda:[0]*len(columns))
    for xs in combinations(range(bound+1),k):
        if sum(xs)!=t:
            continue
        r=row(xs,columns,basis)
        if not any(r):
            continue
        parts=[a-i for i,a in enumerate(xs)]
        cols=tuple(sum(a>=j for a in parts) for j in range(1,max(parts)+1))
        for mon,c in schur(k,cols).items():
            for j,s in enumerate(r):
                G[mon][j]+=s*c
    return fmpz_mat([G[a] for a in mons(k,d)]).transpose()


@cache
def restrict(k,m):
    """Substitute z_i=xi_i-v, z_k=(k-1)v where xi is centered."""
    if not m:
        return {():1}
    r=m[-1]
    D=defaultdict(int)
    for q,c in restrict(k,m[:-1]).items():
        for i in range(min(k-1,r)+1):
            if i==1:continue
            u=tuple(sorted(q+(i,))) if i else q
            w=comb(k-1-i,r-i)
            if r>i:
                w-=(k-1)*comb(k-1-i,r-i-1)
            D[u]+=c*(-1)**(r-i)*w
    return D


def identity(n):
    return fmpz_mat([[int(i==j) for j in range(n)] for i in range(n)]) if n else fmpz_mat(0,0)


def annihilator(space):
    """Integer row basis of a rational orthogonal complement."""
    if not space.ncols():
        return fmpz_mat(0,0)
    if not space.nrows():
        return identity(space.ncols())
    Q,r=space.nullspace()
    if not r:
        return fmpz_mat(0,space.ncols())
    out=[]
    for i in range(r):
        v=[int(Q[j,i]) for j in range(Q.nrows())]
        g=gcd(*v)
        out.append([x//g for x in v])
    return fmpz_mat(out)


@cache
def lower_tests(k,d):
    n=len(mons(k,d))
    A=[]
    for e in range(d+1):
        X=tests(k-1,e)
        if X.nrows():
            Z=fmpz_mat([[restrict(k,m).get(a,0) for m in mons(k,d)] for a in mons(k-1,e)])
            A.extend((X*Z).tolist())
    return fmpz_mat(A) if A else fmpz_mat(0,n)


@cache
def tests(k,d):
    n=len(mons(k,d))
    if not n:
        return fmpz_mat(0,0)
    q={4:2,5:6,6:11,7:18}[k]
    if d<q:
        return identity(n)
    if k==4:
        return fmpz_mat(0,n)
    if (k,d) in ((6,11),(7,18)):
        Y=actual(k,d)
        assert Y.rank()=={6:1,7:3}[k]
        return annihilator(Y)
    # Once the primitive degrees of k have been certified,
    # the ideal agrees with all inherited tests above those degrees.
    return annihilator(annihilator(lower_tests(k,d)))


def verify():
    start=perf_counter()
    expect={7:((16,1),(17,2),(18,7)),8:((26,10),(27,15),(28,30))}
    for k,data in expect.items():
        for d,num in data:
            X=lower_tests(k,d)
            r=X.rank()
            print(k,d,'rows',X.nrows(),'columns',X.ncols(),'rank',r,'U',X.ncols()-r,
                  'seconds',round(perf_counter()-start,2),flush=True)
            assert X.ncols()-r==num


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Do not use -O")
    verify()
