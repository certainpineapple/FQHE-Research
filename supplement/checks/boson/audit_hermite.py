"""Checks of interpolation identities that do not rely on the rank targets.

For the evaluation check, keep all l particle positions labelled, perform
the multilinear extraction over all of them, and do not use confluent
columns, normalized rational functions or derivative recurrences.
"""
from collections import defaultdict
from math import prod
from itertools import combinations
from hermite_cert import (P, Mod, Z, labels, s, sign, cut, image, Evaluate, Residues,
                        raising, points, realspace, size, deriv, basis, quotient, stack)
from independent import terms, lincomb

def explicit_raise(src,F):
    res=defaultdict(int)
    for mu,c in src.items():
        for b in set(mu):
            u=list(mu)
            u.remove(b)
            u.append(b+1)
            res[tuple(sorted(u))]+=c*(b-F)*u.count(b+1)
    return {k:v for k,v in res.items() if v}

def check_raise():
    count=0
    for l in range(3,8):
        for e in range(2 if l>=6 else 3):
            for F in (0,16):
                for poly,z in zip(terms(l,e),raising(l,e,F).transpose().tolist(),strict=True):
                    assert explicit_raise(poly,F)==lincomb(l,e+1,z)
                    count+=1
    print('Direct raising comparisons',count,flush=True)

def naive(seq,coords):
    l=len(seq)
    assert len(coords)==l and all(coords)
    rows=[]
    for x in coords:
        rows.append([[(1,b+d+1,(b+d+1)*(b+d+2))[r]*pow(x,b+d,P)%P
                        for b in range(l)] for d,r in seq])
    value=0
    for a in range(1,l+1):
        for subset in combinations(rows,a):
            M=[[sum(line)%P for line in zip(*row)] for row in zip(*subset)]
            value+=(-1)**(l-a)*int(Mod(M,P).det())
    return value%P

def evals(X,Y,seqs,fast=True):
    k,j=len(X),len(Y)
    v=Evaluate(k,j,seqs)(X,Y,fast=fast)
    scalar=(-1)**(k*j)*pow(12,j,P)*pow(2,1-k,P)
    return [a*scalar%P for a in v]

def check_eval():
    count=0
    for l in range(4,10):
        for j in range(1,(l-1)//3+1):
            k=l-3*j
            X,Y=points(k,j,54)
            for e in (0,1,2):
                L=labels(l,e)
                sel=sorted({0,len(L)//3,len(L)-1})
                S=[L[i] for i in sel]
                a=evals(X,Y,S)
                b=evals(X,Y,S,fast=False)
                c=[naive(z,X+[y for y in Y for _ in range(3)]) for z in S]
                assert a==b==c,(l,e,j,a,b,c)
                count+=len(S)
    print('Fully labelled determinant comparisons',count,flush=True)

def check_interpolation(k,j,e,ax,ay,wx,wy):
    l=k+3*j
    d=s(k)+e;t=s(l)+e
    T=realspace(k,j,d,ax,ay)
    assert T.ncols()
    A=ax+4*j;B=ay+4*(l-3)
    W=k*wx+j*wy
    parts=[]
    for q,w,cap in ((1,wx,A),(3,wy,B)):
        if not w:continue
        m=cap-w+1
        v=t-m-s(l-q)
        if v<0:continue
        U=(cut(l,e,q,v)*T)*(12 if q==3 else 1)
        if not U.is_zero():
            parts.append(Residues(k,j,d,ax,ay,m,v,U,q,wx,wy))
    assert parts
    X,Y=points(k,j,71)
    blocks=[r.values(X,Y,lead=True) for r in parts]
    S=[[sum(x)%P for x in zip(*r,strict=True)] for r in zip(*blocks,strict=True)]
    assert not any(map(any,S[:-1]))
    exact=evals(X,Y,labels(l,e))
    mul=(-1)**(k*A+j*B+t+W-1)
    v=[sum(int(c)*z for c,z in zip(col,exact,strict=True))%P
       for col in T.transpose().tolist()]
    assert [(a*mul)%P for a in S[-1]]==v and any(v)
    print('Reconstruction',k,j,e,ax,ay,wx,wy,'columns',len(v),flush=True)

def verify():
    check_raise()
    check_eval()
    for row in [(3,1,0,1,0,3,2),(4,3,4-2,5,2,4,3),(6,2,3,8,2,5,2),
                (8,2,4,11,2,4,3),(9,2,4,10,1,2,0)]:
        check_interpolation(*row)
    print('All interpolation identity checks passed.')
if __name__=='__main__':
    verify()

