"""Finite data for the normalized nine-electron and multi-point restrictions."""
from itertools import product
from math import comb
from readout import labels, cols, row, det_mod, P
from charged_check import det

if not __debug__:
    raise SystemExit('Keep assertions enabled.')

ROWS9 = [(0, 1, 2) + rest for rest in [
    (8, 9, 10, 11, 13, 18), (7, 8, 10, 11, 15, 18),
    (7, 8, 10, 11, 16, 17), (5, 8, 12, 13, 14, 17),
    (6, 8, 10, 13, 15, 17), (8, 9, 10, 11, 15, 16),
    (5, 9, 10, 13, 15, 17), (5, 10, 11, 12, 15, 16),
    (5, 9, 10, 13, 14, 18)]]

def t(a):
    n=sum(a)
    return n*(n-1)+sum(comb(v,2)-i*v for i,v in enumerate(a))

def s(n):
    return ((3*n-1)*(7*n-7)-(n+1))//2

def readout():
    assert len(ROWS9)==len(cols)==9
    assert all(sum(x)==72 and x[:3]==(0,1,2) and tuple(sorted(set(x)))==x for x in ROWS9)
    assert [a for a in product(range(10),repeat=3) if sum(a)==9 and t(a)<=71]==[(2,3,4)]
    # Shifts greater than two already require degree >=73, since the first
    # eight shifts have sum -2. All 72-columns are therefore included.
    assert sum(d for d,r in labels[:8])==-2
    M = [row(xs,reverse_order=True) for xs in ROWS9]
    n=int(det(M))
    assert det_mod(M)==n%P==64734 and n
    a=[labels.index((i-j,j)) for j in range(3) for i in range(3)]
    c=cols.index(tuple(sorted(a)))
    sign=(-1)**sum(i>j for u,i in enumerate(a) for j in a[u+1:])
    coeff=[sign*(-1)**(u+c)*int(det([x[:c]+x[c+1:] for i,x in enumerate(M) if i!=u])) for u in range(9)]
    assert [sum(coeff[i]*M[i][j] for i in range(9)) for j in range(9)]==[sign*n*(j==c) for j in range(9)]
    print('W from 012, shape',len(M),'balanced column',c+1,'orientation',sign)
    print('Nine-electron determinant mod',P,'=',n%P)
    print('Integer W numerator',coeff)
    print('Integer W denominator',n)

def bounds():
    cases=0
    for n in (43,44,45):
        for x in product(range(-3,4),repeat=3):
            if sum(x)!=-2 or sum(j*j for j in x)>14:continue
            a=tuple(n-2+i-v for i,v in enumerate(x))
            e=sum(j*j for j in x)//2-1
            assert sum(a)==3*n-1 and t(a)==s(n)+e and 0<=e<=6
            v=n-17
            rest=[u-v for u in a]
            assert min(rest)>=12 and max(rest)<=20 and v-max(rest)>=6
            cases+=1
    print('Residual color lists at n=43,44,45',cases)
    tests=0
    for r in range(2,180):
        for m in range(20*r+26,20*r+32):
            n1=43+(m-43)%3
            n2=44+(m-44)%3
            L1=(m-n1)//3-r
            L2=(m-n2)//3-r+1
            assert 3*L1>=5*r and 3*L2>=17*(r-1)
            g=(m-2,m,m+2)
            prev=None
            E=0
            for i,q in enumerate([(1,0,0),(1,-1,1),(0,1,0),(0,0,1)]):
                a=tuple(u-v for u,v in zip(g,q))
                d=sum(u*v for u,v in zip(a,q))
                e=t(a)-s(m)
                key=(a[1]+2*a[2],a[1])
                assert (d,e)==[(m-3,2),(m-3,2),(m-1,1),(m+1,0)][i]
                assert d-3*r-3*L1>=0 and (prev is None or key<prev)
                j=2 if prev is None else E
                if prev is not None:assert 3*L1>=r*(E-2)
                E=j+e
                assert E==[4,6,7,7][i]
                prev=key
            assert s(m)-s(m-1)==3*(7*m-7)-4
            for e in range(7):
                D=3*L2+6+e
                assert D+1>=(7+e)+(r-1)*(e+11)
            b=3*n2-1
            assert 9*(7*m-7)-144-189*(r-1+L2-1)==21*b+3
            tests+=1
    print('Two reductions and Hermite bounds',tests,'sample pairs')
    print('All checks passed.')

if __name__=='__main__':
    readout()
    bounds()
