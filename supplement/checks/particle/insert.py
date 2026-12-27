"""Certify a finite terminal injectivity test for the one-electron insertion.
P is any symmetric polynomial in z_i-x with exponents 0,1,2.  We use
only the 6-variable minimal disk column at degree 26, then reduce modulo 65521.
No spectral calculation.
"""
from collections import defaultdict
from math import comb
from itertools import product
from ker10 import reduce_mod

def phi():
    with open('replay/local/disk_6_26.csv') as f:
        next(f)
        rows={}
        for row in f:
            *a,v=map(int,row.split(','))
            assert len(a)==6
            if v:rows[tuple(a)]=v
        return rows
def sign(a):return (-1)**sum(x>y for j,x in enumerate(a) for y in a[j+1:])
def columns(D):
    U=[defaultdict(int) for i in range(13)]
    for a,v in D.items():
        for d in product(range(3),repeat=6):
            k=sum(d)
            b=tuple(x+y for x,y in zip(a,d))
            if len(set(b))<6:continue
            b0=tuple(sorted(b));s=sign(b)
            U[k][(d.count(2),b0)]+=s*v
    # In multiplying an alternant by a monomial symmetric m_lambda, distribute
    # the distinct permutations over the first ordered monomial, then sort.
    for g in range(13):
        for r in range(max(0,g-6),g//2+1):
            q=g-2*r
            X=defaultdict(int)
            # m_(2^r,1^q) (z-x).  After translation, a resulting monomial
            # (2^u,1^v,0^w) has all u twos from twos, l of the v ones
            # from twos, and the remaining original powers chosen in zeros.
            for k in range(g+1):
                for (u,b),c in U[k].items():
                    v=k-2*u;w=6-u-v
                    h=g-k
                    if u>r or h in b:continue
                    weight=0
                    for l in range(v+1):
                        a2=r-u-l; a1=q-v+l
                        if min(a2,a1)<0 or a2+a1>w:continue
                        weight+=comb(v,l)*2**l*comb(w,a2)*comb(w-a2,a1)
                    if weight:
                        B=b+(h,);J=tuple(sorted(B))
                        X[J]+=c*weight*sign(B)*(-1)**h
            yield (g,r),{a:x for a,x in X.items() if x}

def main():
    cols=list(columns(phi()))
    assert len(cols)==28
    A=defaultdict(dict)
    for j,((g,r),column) in enumerate(cols):
        d=defaultdict(int)
        for a,v in column.items():
            assert len(a)==7 and sum(a)==26+g
            A[a][j]=v
            for i,p in enumerate(a):
                if p and (not i or a[i-1]<p-1):
                    d[a[:i]+(p-1,)+a[i+1:]]+=p*v
        assert not any(d.values())
    ranks=[]
    for g in range(13):
        n=sum(d==g for (d,r),c in cols)
        p=reduce_mod([v for a,v in A.items() if sum(a)==26+g],28)
        ranks.append(p)
        print(g,n,p,flush=True)
    print('total',sum(ranks),'rows',len(A),'sorted minors mod 65521')
    assert sum(ranks)==28
if __name__=='__main__':main()

