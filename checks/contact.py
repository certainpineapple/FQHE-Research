"""Independent finite derivation of the three contact coefficients, on Sym^6 at degree 18."""
from itertools import permutations
from collections import defaultdict,Counter
from functools import cache
import sympy as s
def parts(n,t,m=0):
    if not n:
        if t==0:yield ()
        return
    for i in range(m,t//n+1):
        for a in parts(n-1,t-i,i):yield (i,)+a
def six():
    labels=[p for p in parts(6,18)if all(sum(p[:r])>=b for r,b in [(3,2),(4,6),(5,11)])]
    ix={a:i for i,a in enumerate(labels)}
    D=s.zeros(len(list(parts(6,17))),len(labels))
    for i,a in enumerate(parts(6,17)):
        for j,m in enumerate(a):
            b=tuple(sorted(a[:j]+(m+1,)+a[j+1:]))
            if b in ix:D[i,ix[b]]+=m+1
    K=s.Matrix.hstack(*D.nullspace())
    print('six-body leading terms:',len(labels),'translation-invariant dimension',K.cols)
    assert len(labels)==74 and K.cols==3
    def unit(b):
        u=s.zeros(1,len(labels))
        if min(b)>=0 and tuple(sorted(b)) in ix:u[0,ix[tuple(sorted(b))]]=1
        return u
    @cache
    def delta(a):
        v=s.zeros(1,len(labels))
        for u in permutations(range(6)):
            if any(x>y for x,y in zip(u,a)):continue
            sign=(-1)**sum(x>y for i,x in enumerate(u)for y in u[i+1:])
            v+=sign*unit(tuple(y-x for x,y in zip(u,a)))
        return v
    def ev(r,i,j):
        return sum((unit((0,0,a,r-a,i,j)) for a in range(r+1)),s.zeros(1,len(labels)))
    C=sum((ev(6,i,12-i) for i in range(13)),s.zeros(1,len(labels)))
    B=ev(6,5,7)
    A=ev(12,2,4)-B/4
    ell=49*delta((0,1,5,6,10,11))+283*delta((0,1,4,7,10,11))-20*delta((0,1,4,7,9,12))
    M=C.col_join(A).col_join(B)*K
    print('det',M.det(),'ell on (C,A,B):',ell*K*M.inv())
    assert ell*K*M.inv()==s.Matrix([[49,136,-6]])
    # Seven slots. For each k of disjoint pairs, the minimal Sym degree using
    # the five-body condition is obtained by grouping equal pair centers.
    for r in range(3,8):
        deg=[]
        for k in range(1+r//2):
            z=r-2*k
            for a in (p for l in range(k+1) for p in parts(l,k,1)):
                deg.append(3*k*(k-1)+z*(z-1)+2*k*z+
                    2*sum(min(x,y)for j,x in enumerate(a)for y in a[j+1:])+z*(k-len(a)))
        print(r,'P minimum',min(deg))
        assert min(deg)==[2,6,11,18,26][r-3]
if __name__=='__main__':six()
