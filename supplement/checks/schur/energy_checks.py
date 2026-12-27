"""Exact energy, small certificates in the five- and six-body proofs, and spectral moments."""
from blocks import (Q,Mat,cm_basis,relative_block,mass,green,interval)
from math import comb,factorial as fac
from fractions import Fraction as Fr
from itertools import permutations
from ideal_checks import parity
from collections import defaultdict
if not __debug__: raise RuntimeError('Use normal Python without -O.')


def green4():
    H,M,a=relative_block(4,6)
    B,F,Y=cm_basis(4,6)
    b=Mat(H.nrows(),1)
    b[a,0]=1
    v=H.solve(b)
    assert H*v==b and v[a,0]==green(4,0)[0]
    state=((0,1),(0,2),(1,2),(12,2))
    x=sum(z*v[j,0] for j,z in Y[B.index(state)].items())/v[a,0]
    # The overlap with the normalized coefficient having the distinguished
    # electron in (12,2) and the others in the unique degree -4 state.
    prob=x**2*Q(mass(state),4*mass(B[F[a]]))
    theta2=prob*Q(4,3)**12
    assert Q(862568,10**15)<theta2<Q(862569,10**15)
    print('Slater coefficient',interval(x,20))
    print('Jacobi amplitude square',interval(theta2,21))
    return theta2


def lift_constant():
    def mul(p,q):
        r=defaultdict(Fr)
        for a,x in p.items():
            for b,y in q.items():
                r[tuple(i+j for i,j in zip(a,b))]+=x*y
        return r
    def norm(p): return sum(c*c*fac(a)*fac(b)*fac(d) for (a,b,d),c in p.items())
    D={p:parity(p) for p in permutations(range(3))}
    NN=norm(mul(mul(D,D),D))
    assert NN==803520 and norm(D)==12
    estimates=[Fr(NN,132**2*12)]
    for j in (2,3):
        p=defaultdict(Fr)
        for i in range(3):
            li={tuple(int(k==r) for k in range(3)):Fr(int(i==r))-Fr(1,3)
                for r in range(3)}
            poly={(0,0,0):1}
            for _ in range(j): poly=mul(li,poly)
            for key,c in poly.items(): p[key]+=c
        n=norm(mul(D,p))
        assert n=={2:192,3:480}[j]
        estimates.append(Fr(9*fac(6+j)*NN,fac(6)*132**2*n))
    assert max(estimates)*Fr(87,79)<500
    print('squared lift bounds, trimer',*[str(x) for x in estimates])


def tail_errors(delta,w):
    for m,target in [(300,Q(754,10**4)),(350,Q(7565626,10**8))]:
        n=m-7
        D,L=19,5
        a=14*sum(Q(comb(n,j)*comb(D,j),2**(n-j)) for j in range(D+1))
        tau=sum(Q(comb(n+D,D)*comb(n+D,j)**2,comb(n,j))*Q(5,8)**(n-j)
                for j in range(L+1))
        assert a<Q(1,2)
        assert Q(n+1,2*(n+1-D))<1
        assert Q(5,8)*Q(n+D+1,n+1)*Q(n+D+1,n+D+1-L)**2<1
        rhs=delta-w*target-660*a-900000*tau
        assert rhs>0 and rhs**2>300**2*7500*tau
        print('all m >=',m,'certified width beyond',target,'(bare LLL V1 = 1)')


def run():
    w=Q(8,87)
    f=[green(4,t)[0] for t in range(3)]
    e=[1/sum(comb(j,i)*w**i*(1-w)**(j-i)*f[i] for i in range(j+1))
       for j in range(3)]
    delta=e[1]-e[0]
    assert green(4,0)[1]*e[0]**2<3
    assert Q(7565627697486,10**14)<delta/w<Q(7565627697487,10**14)
    d2=(e[2]-2*e[1]+e[0])/w
    assert Q(687836,10**8)<d2<Q(687837,10**8)
    print('six-body limit, eight-body witness (V1 = 1)',interval(delta/w),interval(d2))
    H,M,a=relative_block(3,3)
    assert H[a,a]==Q(6,29) and (H**2)[a,a]==Q(381,1682)
    assert (H**2)[a,a]-H[a,a]==Q(33,1682)
    print('trimer moments', H[a,a], (H**2)[a,a])
    theta2=green4()
    kappa=theta2*Q(3,4)*w*Q(5,8)**15*Q(8,3)**3/(fac(12)*fac(3))
    assert Q(222138,10**25)<6*kappa/w<Q(222139,10**25)
    print('5-body leading coefficient 6*kappa/w',interval(6*kappa/w,33))
    lift_constant()
    tail_errors(delta,w)
    print('All rational inequalities passed.')


if __name__=='__main__':
    run()
