"""Finite specialization route; exact rational functions of F by Cramer's rule."""
from blocks import Q,Mat
from itertools import combinations
from math import comb,factorial as fact,prod
from functools import cache
if not __debug__: raise RuntimeError('Use normal Python without -O.')


def basis(d):
    orbs=[(a,b)for b in range(3)for a in range(d+5)]
    return [(i,j)for i,j in combinations(orbs,2)if i[0]-i[1]+j[0]-j[1]==d]


B,C=basis(1),basis(-1)
assert (len(B),len(C))==(18,9)
def index(i,j):
    if i==j: return 0,0
    return (B.index((i,j)),1) if (i,j) in B else (B.index((j,i)),-1)


K=Mat(18,9)
for col,((a,b),(c,d))in enumerate(C):
    for i in range(3):
        row,sign=index((a+i,b),(c+2-i,d))
        K[row,col]+=sign*comb(2,i)*(-1)**i
assert K.rank()==9
x=Mat(18,1)
for a in range(3):
    for b in range(3):
        row,sign=index((a,a),(b+1,b))
        x[row,0]+=sign*comb(2,a)*comb(2,b)


def weights(F):
    @cache
    def gram(i,j):
        if i[0]-i[1]!=j[0]-j[1]:return 0
        a=i[0]+j[1]
        return fact(a)*prod(F+q for q in range(-2,5-a))
    G=Mat([[gram(i,k)*gram(j,l)-gram(i,l)*gram(j,k) for k,l in B] for i,j in B])
    def L(i):
        a,c=i
        r=a-c
        if r<0:return []
        f=Q(fact(a)*prod(F+j for j in range(1-r,3-a)),fact(r)*(F+2)*(F+3))
        return [((r+b,b),f*comb(2,b)) for b in range(3)]
    num=Mat(18,18)
    for col,(i,j) in enumerate(B):
        for h,t in L(i):
            row,sign=index(h,j);num[row,col]+=sign*t
        for h,t in L(j):
            row,sign=index(i,h);num[row,col]+=sign*t
    assert num*x==2*x and G*num==num.transpose()*G
    y=K.transpose()*G
    v=x-K*(y*K).solve(y*x)
    assert y*v==Mat(9,1)
    g=(x.transpose()*G*x)[0,0]
    w=(x.transpose()*G*v)[0,0]/g
    h1=(v.transpose()*G*num*v)[0,0]/g-2*w*w
    return w,h1/w


def rational_fit(values,d):
    T=Mat([[v*i**j for j in range(d)]+[-i**j for j in range(d+1)]
           for i,v in values[:2*d+1]])
    y=Mat([[-v*i**d] for i,v in values[:2*d+1]])
    try:
        z=T.solve(y)
    except ZeroDivisionError:
        return
    A=[z[j,0] for j in range(d,2*d+1)]
    B=[z[j,0] for j in range(d)]+[Q(1)]
    for i,v in values:
        a=sum(c*i**j for j,c in enumerate(A))
        b=sum(c*i**j for j,c in enumerate(B))
        if not b or a!=v*b:return
    return A,B


def run():
    samples=[(i,weights(i)) for i in range(3,3+401)]
    for F,(w,b) in samples:
        den=3*(F+2)*(F+3)**2*(29*F**2+9*F-8)
        assert den>0
        assert w==Q(2*F*(F+1)**2*(2*F+1)*(2*F+3),den)
        assert b==Q(2*(F-1)*(F+4)*(2*F+3)*(7*F**2+7*F-12),den)
    for tag,j,goal in [('w',0,Q(8,87)),('b',1,Q(28,87))]:
        data=[(i,e[j]) for i,e in samples]
        for d in range(1,41):
            sol=rational_fit(data,d)
            if sol:
                A,B=sol
                print(tag,d,A,B,flush=True)
                assert A[-1]==goal
                break
        else: raise AssertionError('degree > 40')
    print('All 401 substitutions passed.')


if __name__=='__main__':run()
