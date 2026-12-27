"""Exact pole-count bound for singular rows of the CF lift.
Only the input charges and oscillator weights are used. No system size is fitted.
"""
from itertools import product
from math import isqrt
from fock import data, weight
from two_fields import read_fields

def per_color(q,L):
    return (isqrt(q*q+4*L)-q)//2

def term_bound(q,w):
    return sum(per_color(a,sum(modes)) for a,modes in zip(q,w))

def energy_bound(q,L):
    return max(sum(r) for r in product(*(range(per_color(a,L)+1) for a in q))
               if sum(max(0,n*(n+a)) for a,n in zip(q,r))<=L)

def levels(h,e):
    # independent box, justified by sum_i (q_i+3/2-i)^2=2w+11/4
    # 9/4+1/4+1/4=11/4
    fmin={1:0,2:1,3:2}[h]
    M=e+fmin
    B=2+isqrt(2*M+3)
    states={(q,M-weight(q)) for i,j in product(range(-B,B+1),repeat=2)
                  if weight(q:=(i,j,h-i-j))<=M}
    assert states==set(data(h,e))
    return max(energy_bound(q,L) for q,L in states)

if __name__=='__main__':
    for name,F in zip(('U','V'),read_fields()):
        u=max(term_bound(q,w)for q,w in F)
        assert u==2
        print(name,'terms',len(F),'max',u)
    for h,table in [(1,[1,2,2]),(2,[1,1,2,2,3]),(3,[0,1,1,2,2,3,3,3])]:
        vals=[levels(h,e)for e in range(len(table))]
        assert vals==table,(h,vals,table)
        print('h',h,'e=0..',len(table)-1,vals)

