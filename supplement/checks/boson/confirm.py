"""Rebuild the degree-48 rank certificates with a different prime and points."""
from math import isqrt
import hermite_cert as H

p=1000003
assert all(p%i for i in range(2,isqrt(p)+1))
def coords(k,j,i):
    u=541*(i+1)+29
    a=[]
    while len(a)<k+j:
        u=(48271*u)%2147483647
        if u%p not in a:
            a.append(u%p)
    return a[:k],a[k:]
H.P=p
H.points=coords
import cut48
print('Alternative prime',p,'independent point sequence',flush=True)
cut48.verify()
print('Second pass confirmed all ranks.',flush=True)
