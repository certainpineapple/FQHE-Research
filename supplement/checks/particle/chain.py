"""Integer test for one recurrent link of the Krylov argument.
Only the nine-body column at t=71 and a ten-body affine coefficient enter.
"""
from itertools import permutations
from csv import reader
import math
from verify_small import coefficient
def sign(a):
    return (-1)**sum(v>u for i,u in enumerate(a) for v in a[:i])
def alternant(p,y,terms):
    return sum(s*math.prod(y[j]**p[i] for i,j in enumerate(pi)) for s,pi in terms)
def test():
    from pathlib import Path
    with Path('replay/local/disk_9_71.csv').open() as f:
        R=reader(f);next(R)
        D=[tuple(map(int,a)) for a in R]
    assert len(D)>0 and all(len(a)==10 and sum(a[:9])==71 for a in D)
    y=(-8,-4,-2,1,3,10)
    assert sum(y)==0 and len(set(y))==6
    perms=[(sign(b),b) for b in permutations(range(6))]
    rows=[a for a in D if a[:3]==(0,1,2)]
    val=sum(a[-1]*alternant(a[3:9],y,perms) for a in rows)
    print('E3 at zero',len(rows),'terms',y,val,'mod 65521',val%65521)
    assert val==-138585939695246725095548004391147305188594810880000000
    # In the repeated contact the active coordinate contributes (x-zbar)^24.
    # The coefficient of zbar^21 is nonzero, from its cubic jet.
    print('abs coefficient of zbar^21 up to antisymmetrization',abs(val)*math.comb(24,3))
    ops9=[(-2,2),(-1,1),(-1,2)]+[(i,j) for i in range(2) for j in range(3)]
    root9=(0,1,2,5,8,10,13,15,17)
    assert coefficient(ops9,root9)==dict((a[:9],a[-1]) for a in D)[root9]==6527232
    ops10=[(-3,3),(-2,2),(-1,1),(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0)]
    root10=(0,1,2,3,8,11,13,16,19,22)
    assert coefficient(ops10,root10)==745344
    assert coefficient([(-2,2),(-1,1),(0,0)],(0,1,2))==-132
    print('first, subsequent and spectator leading factors verified')
if __name__=='__main__':test()

