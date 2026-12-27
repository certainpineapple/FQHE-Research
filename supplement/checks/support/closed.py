"""Exact coefficient of a closed shell, by three determinant expansions.
No external libraries are required. This program does not compute norms.
"""
from functools import lru_cache
from math import prod
from itertools import combinations
from readout import bits, sign


def closed_coefficient(n, powers, modulus=None):
    """Ordered coefficient of z^powers, where N=3n, F=7n-5."""
    N,F=3*n,7*n-5
    labels=sorted((a-r,r) for a in range(n) for r in range(3))
    assert len(powers)==N and sum(powers)==N*F//2
    if len(set(powers))<N:
        return 0
    parity=sum(a>b for i,a in enumerate(powers) for b in powers[i+1:])
    targets=sorted(powers)
    m=(1<<N)-1
    ways=[]
    for x in targets:
        entries=[]
        for i,(d,r) in enumerate(labels):
            q=x-d
            w=prod(x+j for j in range(1,r+1))*prod(F-x+j for j in range(1,3-r))
            for u in range(max(0,q-N+1),min(N-1,q)+1):
                entries.append((i,u,q-u,w))
        ways.append(entries)
    # The sorted remaining indices must realize every prefix sum bound.
    need=[sum(targets[:i+1]) for i in range(N)]

    @lru_cache(None)
    def f(R,A,B):
        if R==0:
            return 1
        acc=0
        for k,(i,u,v) in enumerate(zip(bits(R),bits(A),bits(B))):
            acc+=labels[i][0]+u+v
            if acc>need[k]:
                return 0
        ans=0
        for i,u,v,w in ways[R.bit_count()-1]:
            if ((R>>i)&(A>>u)&(B>>v)&1):
                a,b=A^(1<<u),B^(1<<v)
                if a>b:
                    a,b=b,a
                ans+=sign(R,i)*sign(A,u)*sign(B,v)*w*f(R^(1<<i),a,b)
        return ans if modulus is None else ans%modulus
    result=(-1)**parity*f(m,m,m)
    f.cache_clear()
    return result if modulus is None else result%modulus


def verify():
    outs=[(20,23),(21,22)]
    ins=[(0,1,2,5,8,10)+tail for tail in [(13,16,19,21),(14,16,19,20)]]
    assert outs==[v for v in combinations(range(24),2) if sum(v)==43]
    assert all(sum(v)==95 for v in ins)
    matrix=[[closed_coefficient(4,alpha+beta) for beta in outs] for alpha in ins]
    residue=[[x%65521 for x in a] for a in matrix]
    print("k=10, t=95, F=23, N=12, unnormalized determinant basis")
    print("rows",ins,"columns",outs)
    print("exact",matrix)
    print("mod 65521",residue)
    assert residue==[[53148,0],[0,30510]]
    return matrix


if __name__=='__main__':
    verify()
