"""Nine-particle 126 coefficient certificate and upper-bound arithmetic.
Python 3.10+, standard library. No numerical rank estimates.
"""

from math import comb, isqrt
from pathlib import Path
from joint_check import P,basis,oriented,rank,recompute
import json

if not __debug__:raise SystemExit("Python assertions required.")
def sigma(a):
    return tuple(sum(i==r for d,i in a) for r in (2,1))
def low(g):
    return sum(g)*(sum(g)-1)+sum(comb(n,2)-i*n for i,n in enumerate(g))
def certificate():
    doc=json.loads(Path(__file__).with_name('six_rows.json').read_bytes())
    n,t,X,Y,K=(doc[k] for k in ('n','t','rows','values','kernel'))
    assert (n,t)==(9,74) and all(P%i for i in range(2,isqrt(P)+1))
    ops=basis(n,t)
    assert len(ops)==79 and len(X)==len(Y)==len(set(map(tuple,X)))==76 and len(K)==3
    assert all(sorted(set(x))==x and len(x)==n and min(x)>=0 and sum(x)==t for x in X)
    assert all(len(v)==len(ops) and all(type(y)is int for y in v) for v in Y+K)
    goal=oriented((1,2,6))
    ix=ops.index(tuple(sorted(goal)))
    assert ix==35 and [i for i,w in enumerate(ops)if sigma(w)>=(6,2)]==[ix]
    sign=(-1)**sum(a>b for j,a in enumerate(goal) for b in goal[j+1:])
    assert rank(Y)==76 and rank(K)==3
    assert all(v[ix]==0 for v in K)
    assert all(sum(a*b for a,b in zip(y,k))==0 for y in Y for k in K)
    print('9,74 A: Y 76 x 79, kernel 3 x 79, both full row rank mod',P)
    print('Kernel checked over the integers. Coordinate',ix,'oriented sign',sign)
    recompute(doc,True)
    print('All',len(X)*len(ops),'entries of Y reproduced from the three determinants.')
    for n in [5,7,8,9]:
        t=min(low((n+1-j-k,j,k))for j in range(n+2)for k in range(n+2-j))
        gs={5:(1,1,3),7:(0,3,4),8:(0,3,5),9:(1,2,6)}
        g=gs[n]
        assert sum(g)==n and low(g)<t
        print('Group',g,'coefficient at',low(g),'first possible degree at n+1:',t)

def groups(B):
    q,t=divmod(B,6)
    return [(q,0,0,0),(q-1,1,1,0),(q-1,1,0,1),
            (q,1,0,0),(q,0,1,0),(q,0,0,1)][t]

def params(B):
    a,c,d,e=groups(B)
    assert min(a,c,d,e)>=0
    z,b,s,g=a+c,2*a+c+3*d+3*e,9*a+5*c+7*d+8*e,a+c+d+e
    assert B==6*a+3*c+4*d+5*e and s==B+b+z
    assert 0<=s-(3*B+1)//2<=1 and s<=(8*B+4)//5
    assert abs(3*b-B)<=5 and abs(6*z-B)<=6
    return a,b,z,s,g

def sizes():
    for m in range(8,4001):
        B=m+2
        a,b,z,s,g=params(B)
        n=3*m-1;d=m-b;v=m-3-z
        assert g>=2 and v>=d-1 and d>=2
        assert 10<=s and 2*(n-s)>=3*m-11
        assert comb(n-s+2,2)>=3*m-4
        if m<=14:print('Single hole m, B, z, b, s, g:',m,B,z,b,s,g)
    print('Single-hole arithmetic checked for 8 <= m <= 4000.')
    cases=0
    for h in range(1,39):
        for m in range(14*h+6,14*h+12):
            for j in range(1,h+1):
                B=m+3-j
                a,b,z,s,g=params(B)
                assert a>=h and b-z>=2*h+2
                for p2 in range(j):
                    for p1 in range(h-p2+1):
                        p0=h-p1-p2
                        u=j-1-p2;d=m-p1-b;v=m-2-p0-z-d
                        assert v>=p1+p2 and d-u>=p2 and v+d>=6*h
                        assert d>=p1//2+6*p2
                        assert 3*u+2*(d-u)+v+s==3*m-h
                        cases+=1
    print('Multi-hole arithmetic samples:',cases)
if __name__=='__main__':
    certificate();sizes()
