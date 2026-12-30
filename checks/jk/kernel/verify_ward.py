"""Independent Ward coefficients on labelled monomials; reuse only formal
single-electron deletion and label ordering (propagate.py). No vec, amp, rec.
For the physical reading use translation of the *two* exterior powers.
"""
from itertools import combinations_with_replacement,product
from functools import cache
from math import comb,prod,factorial,gcd
from flint import fmpz_mat as Mat
from propagate import labels,lin,base
from localspace import prime,pivots

@cache
def coef(side,x,stop=1):
    # A row giving [x] of the symmetric quotient. stop=6 takes the coefficient
    # along the unique side's leading line, before converting to physical norm.
    k=stop+len(x)
    d=(11 if stop==6 else 0)+sum(x)
    e=d-base(k)
    if stop==1:
        k=len(x);e=d-base(k)
        if k==1:return Mat([[int(A[0][1]==0) for A in labels(1,e)]])
    if k==6 and stop==6:return Mat([[1]])
    v=e+base(k)-x[-1]-base(k-1)
    if v<0:return Mat(1,len(labels(k,e)))
    assert e<=5 and v<=5,(side,x,e,v)
    return coef(side,x[:-1],stop)*lin(k,e,v,side,2)
@cache
def triple(side,r):
    # Build the raw Y^r triple by *ordered* exponents; group only afterwards.
    v=72-r-35
    S=Mat(len(labels(9,v)),9)
    from collections import Counter
    choices=Counter(tuple(sorted((i,j,r-i-j),reverse=True)) for i in range(r+1) for j in range(r-i+1))
    for (x,y,z),n in choices.items():
        a=72-x-58;b=72-x-y-46
        if a<0 or b<0:continue
        S+=n*lin(10,b,v,side,2)*lin(11,a,b,side,2)*lin(12,1,a,side,2)
    return S
def row(M):return list(map(int,M.tolist()[0]))
def ward(side,a):
    f=Mat(1,len(labels(9,1)));g=f*0
    for j,r in enumerate(a):
        if not r:continue
        u=coef(side,tuple(sorted(a[:j]+(r-1,)+a[j+1:])))
        f+=u;g+=(9-r)*u
    return row(g*triple(side,36)),row(coef(side,a)*triple(side,35)+4*f*triple(side,36))
def probes(k,n,t,lo=0):
    if not k:
        if t==0:yield ()
        return
    for v in range(lo,t//k+1):
        spent=n-t+v; l=10-k
        if max(0,base(l))<=spent<=base(l)+3:
            for u in probes(k-1,n,t-v,v):yield (v,)+u
def delta(v):
    r=[]
    while v:r.append(v[0]);v=[y-x for x,y in zip(v,v[1:])]
    return r
def primitive(v):
    c=gcd(*v) or 1
    return [x//c for x in v]
def certify(A,B,end=None):
    I=pivots((A+B).transpose())
    J=pivots(A+B)
    want=8 if end else 16
    assert len(I)==len(J)==want
    if end:J=list(range(9))
    Q=Mat([[A[i,j] for j in J] for i in I]); R=Mat([[B[i,j] for j in J] for i in I])
    print('detector',end or 'joint','rows',I,'columns',J)
    v=[]
    for s in range(1,19):
        T=Q+s*R
        if end:T=Mat(T.tolist()+[terminal(end,s)])
        v.append(int(T.det()))
    u=primitive(delta(v))
    print('Newton from s=1',u)
    assert u[0] and all(z*u[0]>=0 for z in u)
    assert not any(u[13 if end else 17:])
def lowReads(side):
    # Contract ten-particle descendants against the 14,10,8,7 detector.
    out={}
    z=(14,10,8,7)
    masks=list(product((0,1),repeat=4))
    for h in product(range(5),repeat=4):
        j=sum(h)
        if j>4:continue
        total=Mat(1,9)
        for a in range(j+1):
            b=j-a
            inner=Mat(1,9)
            for u in masks:
                y=12+a+sum(u)
                if y>14:continue
                for v in masks:
                    w=10+b+sum(v)
                    if w>14:continue
                    exps=(y,w)+tuple(i-q-r-s for i,q,r,s in zip(z,h,u,v))
                    E=tuple(sorted(exps))
                    assert sum(E)==61
                    if E[0]<7:continue
                    inner+=(-1)**(sum(u)+sum(v))*coef(side,E,6)
            total+=(-1)**j*comb(22+a,a)*comb(20+b,b)*inner
        out[h]=total
    return out
@cache
def prep(side):return lowReads(side)
def terminal(side,s):
    D=7*s+7;c=10*D-100
    Z=Mat(1,9)
    for h,T in prep(side).items():
        # D^j gave a factor j!; R^j supplies j!/prod(h_i!) times the rising weights.
        w=prod(prod(a-1-D-i for i in range(q)) for a,q in zip((14,10,8,7),h))
        Z+=T*(24*factorial(sum(h))//prod(factorial(q) for q in h))*w*prod(range(c+2+sum(h),c+6))
    return row(Z)
def verify():
    tests=list(probes(9,37,37))
    A=[];B=[]
    for s in 'DJ':
        a=row(triple(s,37))
        A.append((a+[0]*9) if s=='D' else ([0]*9+a))
        B.append([0]*18)
    for x in tests:
        av,bv=ward('D',x);au,bu=ward('J',x)
        A.append(av+au);B.append(bv+bu)
    print('labelled probes',len(tests))
    certify(Mat(A),Mat(B))
    for i,s in enumerate('DJ'):
        certify(Mat([r[9*i:9*i+9] for r in A]),Mat([r[9*i:9*i+9] for r in B]),s)
verify()
