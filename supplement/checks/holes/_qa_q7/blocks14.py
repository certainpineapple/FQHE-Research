"""Exact small witness and support-count checks for the nine-body lower bound."""
from itertools import combinations, permutations
from math import prod, comb
if not __debug__:raise RuntimeError("Enable assertions")
a=tuple(range(14))
b=(0,1,11,8,5,2,10,9,13,7,6,12,3,4)
assert sorted(b)==list(a)
def edges(a):
    return {frozenset(t) for t in zip(a,a[1:]+a[:1])}
def windows(a,n):
    return [set((a+a)[i:i+n]) for i in range(len(a))]
U,V=edges(a),edges(b)
pairs=[(0,1),(3,4),(6,7),(9,10)]
assert U&V=={frozenset(w) for w in pairs}
for x,y in [(a,b),(b,a)]:
    assert all(not h<=k for h in windows(x,3) for k in windows(y,4))
single=[2,5,8,11,12,13]
A=pairs+[(i,) for i in single]
order=[x for c in A for x in c]
assert sorted(order)==list(a)
def weight(i,j):
    s=frozenset((i,j))
    return 2-int(s in U)-int(s in V)
K=[(i,j,sum(weight(x,y) for x in A[i] for y in A[j])) for i in range(10) for j in range(i)]
v=0
# The 2^4 swaps within equal-output pairs give a common factor.
for x in permutations(range(4)):
    for y in permutations(range(4,10)):
        z=x+y
        v+=prod((z[i]-z[j])**e for i,j,e in K)
assert v==319209564345226065539578622782782516521400486878144102400000000000000
# Independent check on the uncontracted 14 indices.
Z=[(i,j,weight(order[i],order[j])) for i in range(14) for j in range(i)]
r=0
for y in permutations(range(4,10)):
    for x in permutations(range(4)):
        z=tuple(u for t in x for u in (t,t))+y
        r+=prod((z[i]-z[j])**e for i,j,e in Z)
assert r==v and r%65521==48516
print('T14 / 16 =',v,'residue',v%65521)
for k,target,want in [(3,2,[]),(7,21,[(3,3,1)]),(8,29,[(3,3,2)]),(9,39,[(3,3,3),(3,4,2),(4,4,1)])]:
    bad=[]
    for i in range(k//2+1):
        for j in range(i,k-i+1):
            l=k-i-j
            q=comb(k,2)+comb(i,2)+comb(j,2)+comb(l,2)-i-max(0,i-1)-max(0,j-1)
            assert q>=target-1
            if q<target:bad.append((i,j,l))
    assert bad==want
    print('k',k,'exceptions',bad)
for s in range(38,44):
    b=next(i for i in (0,1,2) if (s-14*i)%3==0)
    assert s-14*b>=12
print('block checks passed')
