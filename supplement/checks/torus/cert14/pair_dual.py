"""Integer dual witnesses for translation-invariant LLL windows at filling 3/7.
No numerical optimization library is needed. Run without python -O.
"""
from itertools import combinations
from math import prod, factorial, comb, gcd
from collections import defaultdict
from pathlib import Path
from fractions import Fraction as Q
import json
if not __debug__:raise RuntimeError('Assertions must be enabled')
def low(k,space):
    if space=='B':
        return comb(k,2)+min(3*c*c-(2*k+1)*c+k*(k-1)for c in range(k//2+1))
    assert space=='J'
    h=sorted(x-r for x in range(k+1)for r in (0,1,2))
    return max(comb(k,2),k*(k-1)+sum(h[:k]))
def groups(m,space):
    T=defaultdict(list)
    for k in range(m+1):
        for x in combinations(range(m),k):
            if all(sum(x[:j])>=low(j,space)for j in range(1,k+1)):
                T[k,sum(x)].append(x)
    return T
def wt(x):
    return prod(factorial(i)for i in x)
def detpos(A):
    # Fraction-free symmetric Schur complements. Require all leading minors > 0.
    n=len(A)
    assert all(len(x)==n for x in A)
    assert all(A[i][j]==A[j][i]for i in range(n)for j in range(n))
    last=1
    for i in range(n):
        d=A[i][i]
        assert d>0,('nonpositive minor',i,d)
        for j in range(i+1,n):
            for k in range(i+1,n):
                a=A[j][k]*d-A[j][i]*A[i][k]
                assert a%last==0
                A[j][k]=a//last
        last=d
    return last
def val(x,key):
    if 0 not in x:return Q(0)
    if key=='p1':return Q(int(1 in x))
    if key=='short':return Q(sum(7-i for i in x if 1<=i<=6),21)
    if key=='spread':return Q(16,7)*sum(c for i,c in [(1,-46),(3,75),(5,-37),(7,8)]if i in x)
    raise ValueError(key)
def show(item,verify=True):
    mode,key,sign,target,m,den,first,last,rows=item
    assert sign in (-1,1)and den>0 and m>=8
    target=Q(target)
    W={(tuple(i),tuple(j)):z for i,j,z in rows}
    assert len(W)==len(rows)
    for (x,y),z in W.items():
        assert all(tuple(sorted(set(a)))==a and all(0<=i<m-1 for i in a) for a in (x,y))
        assert len(x)==len(y)and sum(x)==sum(y)+1 and type(z)==int
    end=m-1
    def pick(x,y):
        if end in x:
            return factorial(end)*W.get((x[:-1],y[:-1]),0) if end in y else 0
        return 0 if end in y else W.get((x,y),0)
    def T(x,y):
        res=0
        for r,i in enumerate(x):
            if i<end and i+1 not in x:
                res+=pick(x[:r]+(i+1,)+x[r+1:],y)
        for r,j in enumerate(y):
            if j>0 and j-1 not in y:
                res-=j*pick(x,y[:r]+(j-1,)+y[r+1:])
        return res
    def diag(x):
        c=den*(sign*val(x,key)-target)+first*((0 in x)-Q(3,7))+last*((end in x)-Q(3,7))
        assert c.denominator==1
        return 2*wt(x)*int(c)
    B=groups(m,mode);size=0
    for h,g in B.items():
        A=[[T(x,y)+T(y,x)+(diag(x)if x==y else 0)for y in g]for x in g]
        if verify:
            try:detpos(A)
            except AssertionError as er:raise AssertionError((mode,key,h,str(er)))from er
        size+=len(g)
    print('checked',mode,m,key,sign,'bound',str(target),'blocks',len(B),'states',size,
          'largest',max(map(len,B.values())),'coeffs',len(W))
if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('pair_dual.json').read_text('ascii'))
    for item in data:show(item)
    print('INTEGER WINDOW PASS',len(data))

