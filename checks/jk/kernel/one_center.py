"""Integer evaluation of 9-body columns with a triple at the marked point."""
from res_space import inputs,combinations,comb,Random,fmpz_mat,prod,permutations
from itertools import combinations_with_replacement as choose
from functools import cache

def points(k,i):
    return tuple(Random(1973+1491*i).sample([j for j in range(-11,12) if j],k))
def delta(X):
    return prod(x-y for x,y in combinations(X,2))
def base(A,B):
    return delta(A)**6*delta(B)**2*prod(x-y for x in A for y in B)**2
def mono(A,b,m):
    return sum(prod(x**(m-i) for x,i in zip(A,p)) for p in set(permutations(b)))
def shapes(d):
    for x in choose(range(-1,3),2):
        for y in choose(range(-1,3),2):
            if sum(x)+sum(y)==d and min(x)+min(y)>=1 and (d<4 or max(x)+max(y)<=2):
                yield x,y
def eval9(e,Z):
    assert len(Z)==9
    f=[1]
    for z in Z:
        f.append(0)
        for i in range(len(f)-1,0,-1):f[i]-=f[i-1]*z
    T=inputs(9,e)
    @cache
    def col(h,t):
        if h+t==0:
            return [comb(i+t+1,t+1)*f[8-i-t] if i+t+1<=9 else 0 for i in range(9)]
        p=col(h-1,t)
        return [x-p[-1]*y for x,y in zip([0]+p[:-1],f[:0:-1])]
    return [fmpz_mat([col(h,t) for h,t in tset]).det() for tset in T]
def check(d):
    e=5-d
    R=list(shapes(d))
    A=[];B=[]
    def add(Z,y=None):
        a=eval9(e,Z)
        A.append(a)
        B.append(a+(y or [0]*len(R)))
    for i in range(30):
        x,y,z,b,c=points(5,i)
        add((x,y,z)+(b,)*3+(c,)*3)
        add((x,y,z)*2+(0,)*3)
    for i in range(24):
        Z=points(4,100+i)
        X,Y=Z[:2],Z[2:]
        C=[base(X,Y)*mono(X,r,8)*mono(Y,s,4) for r,s in R]
        add(X*2+Y+(0,)*3,C)
    r=fmpz_mat(A).rank();s=fmpz_mat(B).rank()
    print('d, t, labels, shapes, rank over Q, augmented',d,40-d,len(A[0]),len(R),r,s,flush=True)
    assert s==r+len(R) and (r,s)=={2:(54,58),3:(22,28),4:(9,12)}[d]


def inputs_for_one_center():
    # The only needed extra one-center lower orders are 7,8,9.
    # This is the same one-center part as the prior followup calculation.
    from res_cases import Registry
    from res_space import test
    assert test(6,1,11)
    r=Registry()
    r.group(7,1,True,6,-3,0,[(1,0),(2,0),(3,0),(4,0)],11)
    r.group(8,1,True,7,-4,0,[(1,0),(2,0),(3,0),(3,0)],8)
    r.group(9,1,True,7,-5,2,[(1,0)],8)
    assert r.need=={9:4}
    for k,e in [(7,0),(8,0),(8,1),(9,2)]:
        assert r.get(k,1,e,True).dim==0
    print('only nine-particle inputs up to quotient 39 for these one-center rows',flush=True)

def pole_logic():
    # Each matching gives a bound on the sum of its two disjoint pairs.
    for m in (-1,0,1,2):
        for d in range(max(m,1)+1,5):
            if d>2*m:continue
            for r in choose(range(d-6,3),2):
                for s in choose(range(d-6,3),2):
                    if sum(r+s)!=d or max(r)+max(s)>m:continue
                    assert (r,s) in list(shapes(d))
    assert all(b+c+1>4 for b in (3,4) for c in range(1,5))
    print('joint pole implications OK',flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    for d in (2,3,4):check(d)
    pole_logic()
    inputs_for_one_center()
