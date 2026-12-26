"""Independently test local derivatives against every Slater at N_phi=6,11,12.
Includes pairing witnesses for arbitrary statistics. Run with assertions enabled.
"""
if not __debug__: raise RuntimeError("Enable assertions.")
from fractions import Fraction as Q
from itertools import combinations
from collections import defaultdict
from math import comb, prod, factorial
from functools import cache
from pathlib import Path
import csv

def pair(a, h):
    if not a:
        return 1
    return sum((-1)**(a[0]+(j-1)*(h%2))*comb(h,a[0])*pair(a[1:j]+a[j+1:],h)
               for j in range(1,len(a)) if a[0]+a[j]==h)
def witness(p):
    def x(i,j):
        return pair((0,p-1,2*p+i,3*p+1-i,4*p+1+j,5*p+2-j),5*p+1)
    u,v,w=x(1,1),x(0,1),x(0,0)
    t=(3*p+1)**2*u+(9*p**3+43*p**2+19*p+1)*v-4*(p-1)**2*(2*p+1)*w
    assert w==0 and v!=0 and (2*p+1)*u==-(3*p+1)*v
    assert t*(2*p+1)==2*p*(9*p**3+34*p**2+27*p+6)*v
    if p<=3:print("p",p,"a11,a01,a00,ell",u,v,w,t)

# Bareiss determinant for the common-coordinate derivative of a Slater.
def det(A):
    a=[list(row) for row in A]
    m=len(a)
    prev=sign=1
    for j in range(m-1):
        if not a[j][j]:
            i=next((k for k in range(j+1,m) if a[k][j]),None)
            if i is None:return 0
            sign=-sign
            a[j],a[i]=a[i],a[j]
        for i in range(j+1,m):
            for k in range(j+1,m):
                a[i][k]=(a[i][k]*a[j][j]-a[i][j]*a[j][k])//prev
        prev=a[j][j]
    return sign*a[-1][-1]
def test(N_phi):
    table=defaultdict(dict)
    norms={}
    with Path(__file__).resolve().parent.joinpath('contact_tables',f'derivatives_F{N_phi}.tsv').open(encoding='utf8') as f:
        for r in list(csv.reader(f,delimiter='\t'))[1:]:
            k,m,J2=map(int,r[1:4])
            table[k,m,J2][tuple(map(int,r[4].split()))]=Q(r[5])
            norms[k]=Q(r[6])
    @cache
    def G(a):
        return Q(factorial(len(a)),prod(comb(N_phi,i) for i in a))
    for (k,m,j2),dd in table.items():
        d={a:v for a,v in dd.items() if v}
        ket={a:w/G(a) for a,w in d.items()}
        # Build q_s=L_-^s q/s! on the Slater basis and take its bra.
        expected={}
        for j in range(j2+1):
            total=sum(G(a)*v*v for a,v in ket.items())
            assert total==norms[k]*comb(j2,j)
            down=defaultdict(Q)
            for a,v in ket.items():
                expected[a]=G(a)*v
                for i,t in enumerate(a):
                    if t<N_phi and t+1 not in a:
                        down[a[:i]+(t+1,)+a[i+1:]]+=v*(N_phi-t)/(j+1)
            ket={a:v for a,v in down.items() if v}
        assert not ket
        # Independently evaluate every Slater contraction at w=1 by
        # differentiating its columns. Homogeneity supplies the w power.
        count=0
        for a in combinations(range(N_phi+1),k):
            if sum(a)<m:
                assert expected.get(a,0)==0
                continue
            mat=[[comb(x,t) for x in a] for t in range(N_phi+1)]
            got=sum(w*det([mat[t] for t in b]) for b,w in d.items() if all(t<=x for t,x in zip(b,a)))
            assert got==expected.get(a,0),(N_phi,k,a,got)
            count+=1
        print("N_phi,k,Slaters,explicit contact determinants checked for inputs",N_phi,k,comb(N_phi+1,k),count,flush=True)


if __name__ == "__main__":
    for p in range(1,51): witness(p)
    for N_phi in (6,11,12): test(N_phi)
