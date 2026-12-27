"""Two exact checks for the untruncated six-body theorem. Only stdlib."""
from collections import defaultdict
from math import comb
from functools import cache
from pathlib import Path
from counts import (rank,forms,labels,fermion_count,six_missing_peak,six_missing,
                    block_rank)
from readout import det_mod,row,add
from random import Random

@cache
def monomials(d,first=2):
    if d<0:
        return []
    if not d:
        return [()]
    return [(s,)+m for s in range(first,min(6,d)+1) for m in monomials(d-s,s)]


def C(n,j):
    return comb(n,j) if 0<=j<=n else 0


def expand(m):
    """z_1..5 = 1 + xi_i, z6 = -5, sum xi_i=0."""
    A={():1}
    for s in m:
        D=defaultdict(int)
        for a,w in A.items():
            for j in (0,2,3,4,5):
                c=C(5-j,s-j)-5*C(5-j,s-1-j)
                b=tuple(sorted(a+(j,))) if j else a
                D[b]+=w*c
        A=D
    return A


def low_check(d):
    V=[]
    for m in monomials(d):
        A=expand(m)
        w=[0]*(d+1)
        for a,n in A.items():
            for i in a:
                n*=C(4,i)-4*C(4,i-1)
            if n:
                w[sum(a)]+=n
        # After imposing the quadruple evaluation, the relative
        # degree-4 and degree-5 kernels each have one coordinate.
        V.append(w+[A.get((4,),0),A.get((5,),0)])
    return rank(V)


def verify():
    if not __debug__:
        raise RuntimeError("Do not use -O")
    dims=[len(monomials(d)) for d in range(18)]
    low=[low_check(d) for d in range(18)]
    want=dims[:10]+[d//2+2 for d in range(10,18)]
    print("six centered ambient",dims,flush=True)
    print("rank of five-body conditions",low,flush=True)
    assert low==want and sum(dims)-sum(low)==69
    rows,ops=forms(6,32)
    here=Path(__file__).resolve().parent
    ids=[int(s) for s in (here/"six_columns.csv").read_text().splitlines()]
    xs=[tuple(int(t) for t in s.split(",")) for s in (here/"six_labels.csv").read_text().splitlines()]
    assert len(xs)==len(ids)==66 and ids==list(range(66))
    assert all(len(x)==6 and tuple(sorted(set(x)))==x and min(x)>=0 and sum(x)==32 for x in xs)
    A=[row(x,[ops[j] for j in ids],rows) for x in xs]
    det=det_mod(A)
    assert det
    print("degree 32, 66 x 66 determinant mod 65521",det,flush=True)
    for d in range(7,13):
        size=d+6
        excluded=0
        for i in range(3*d+1):
            c=six_missing_peak(size,i)
            free=fermion_count(6,size,i+15)-fermion_count(6,size,i+14)
            assert 0<=c<=free
            if i<=11:
                assert free-c==int(i==11)
            excluded+=c
            assert excluded==six_missing(size,i)
        assert excluded==comb(d+2,2)+d-2
        assert sum(six_missing_peak(size,i)*(6*d-2*i+1) for i in range(3*d+1))==(
            (4*d+1)*comb(d+2,2)+(5*d-15)*(d+1)-18*d+3)
    for F in (12,13):
        t=3*F
        xs=list(labels(6,0,F,t))
        basis,cols=forms(6,t,F,F)
        rng=Random(2026)
        chosen=rng.sample(cols,2*len(xs))
        B={}
        for x in xs:
            add(B,row(x,chosen,basis,physical_flux=F))
        target=len(xs)-comb(F-3,2)-F+7
        assert len(B)==target==block_rank(6,t,"pes",F+1)
        print("F",F,"t",t,"central rank mod 65521",len(B),"target",target,
              flush=True)
    return det


if __name__=="__main__":
    verify()
