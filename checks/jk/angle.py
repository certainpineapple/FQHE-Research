"""Exact coefficients and reduced physical Gram matrices. Python >= 3.9."""
from itertools import permutations, combinations, product
from math import comb, factorial, prod, asin, sqrt, degrees, gcd
from collections import defaultdict
from fractions import Fraction as Q

T = ((-2,2),(-1,1),(-1,2),(0,0),(0,1),(0,2))
R = tuple(range(6))
def sign(a):
    return (-1)**sum(x > y for i,x in enumerate(a) for y in a[i+1:])

def direct():
    # Delta^2 = sum_{r,s permutations} sgn(r) sgn(s) z^(r+s)
    # Group symmetric monomials by sorted exponents.
    delta = defaultdict(int)
    for s in permutations(R):
        delta[tuple(sorted(i+j for i,j in enumerate(s)))] += factorial(6)*sign(s)
    out = defaultdict(int)
    # Assign powers to the labels in column order. Sum over electron
    # permutations by antisymmetrizing the resulting monomial.
    for b,c in delta.items():
        if not c: continue
        orbit = set(permutations(b))
        assert c % len(orbit) == 0
        for p in orbit:
            a = tuple(x+h for x,(h,t) in zip(p,T))
            if len(set(a))<6: continue
            v = prod(comb(x,t)*factorial(t) for x,(h,t) in zip(p,T))
            if v: out[tuple(sorted(a))] += c//len(orbit)*v*sign(a)
    return {a:c for a,c in out.items() if c}

def jk():
    # N_phi(x) = product_i (x-z_i). For each column expand
    # x^(h+t) N_phi^(t+1)(x)/(t+1)! before setting x=z_i.
    out = defaultdict(int)
    for js in product(*(range(6-t) for h,t in T)):
        b = tuple(5+h-j for j,(h,t) in zip(js,T))
        if len(set(b))<6: continue
        v = sign(b)*(-1)**sum(js)*prod(comb(6-j,t+1) for j,(h,t) in zip(js,T))
        # Multiply an alternant by elementary symmetric functions.
        tab = {tuple(sorted(b)):v}
        for j in js:
            if not j: continue
            nxt = defaultdict(int)
            for y,c in tab.items():
                for U in combinations(R,j):
                    a = tuple(x+(i in U) for i,x in enumerate(y))
                    if len(set(a))==6: nxt[a] += c
            tab = nxt
        for a,c in tab.items(): out[a] += c
    return {a:c for a,c in out.items() if c}

def highest(tab):
    z = defaultdict(int)
    for a,c in tab.items():
        assert sum(a)==26 and min(a)>=0
        for i,x in enumerate(a):
            if x and (i==0 or a[i-1]<x-1):
                z[a[:i]+(x-1,)+a[i+1:]] += x*c
    assert not any(z.values())
def gram(d,j,N_phi):
    G = [0,0,0]
    for a in set(d)|set(j):
        w = prod(Q(N_phi**i,comb(N_phi,i)) if N_phi else factorial(i) for i in a)
        x,y = d.get(a,0),j.get(a,0)
        G[0]+=w*x*x
        G[1]+=w*x*y
        G[2]+=w*y*y
    v = 1-Q(G[1]**2,G[0]*G[2])
    assert 0<v<=1
    if not N_phi:
        assert v == Q(4718030904955,3875516210221076)
        print('planar reduced Gram (DD,DJ,JJ)', G)
        u = gcd(*G)
        print('gcd, primitive entries',u,[x//u for x in G])
    print('N_phi',N_phi or 'infinite','sin^2',v, float(v),'angle in degrees',degrees(asin(sqrt(v))))
def check():
    d,j = direct(),jk()
    highest(d)
    highest(j)
    A=(0,1,2,5,8,10)
    B=(0,1,2,6,7,10)
    print('support sizes',len(d),len(j),len(set(d)|set(j)), 'max orbital',max(max(d,key=lambda a:a[-1])[-1],max(j,key=lambda a:a[-1])[-1]))
    print('D,J at A and B',d[A],j[A],d[B],j[B])
    assert (d[A],j[A],d[B],j[B])==(407952,-120,-2719776,780)
    assert d[A]*j[B]-d[B]*j[A]==-8170560
    gram(d,j,None)
if __name__=='__main__': check()
