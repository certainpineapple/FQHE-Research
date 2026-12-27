"""Exact integer contraction of the nine-particle paired leading form.
Two variables: t, the three output splittings, and s, the input trimer splitting.
Compute [t^6 s^3] using the two forced powers of s.
No floating point, no packages.  All conventions are specified in note 78.
"""
from itertools import combinations, permutations, product
from math import prod
def times(p,a,b):
    return [a*p[0]]+[a*p[i]+b*p[i-1] for i in range(1,7)]
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))
def edges():
    # P_9 of (8), pair (0,1) fixed and oriented. Divided by 2 for A/B flip.
    # common difference factors: all C-unmatched edges in L depend on coloring
    others=tuple(range(2,9))
    for aa in combinations(others,2):
        A=(0,)+aa
        for bb in combinations([i for i in others if i not in A],2):
            B=(1,)+bb
            C=tuple(i for i in others if i not in A+B)
            for pp in permutations(bb):
                pairs=set(zip(A,(1,)+pp))
                E=[]
                for X in (A,B,C):
                    for i,j in combinations(X,2):
                        E.extend(((i,j),(i,j)))
                for X,Y in ((A,B),(A,C),(B,C)):
                    E.extend((i,j) for i in X for j in Y if (i,j) not in pairs)
                # fused pair + third require exactly order 2 in s
                H=[(i,j) for i,j in E if i<3 and j<3]
                assert (len(H) in (2,3)) and all(2 in (i,j) for i,j in H)
                assert {i if j==2 else j for i,j in H}=={0,1}
                # Remove the same positive (3s)^2 from every graph. Keep all signs.
                sign=prod(1 if j==2 else -1 for i,j in E if i<3 and j<3)
                yield (sign,[(i,j) for i,j in E if i>=3 or j>=3]+[(0,2)]*(len(H)-2))
graph=list(edges())
def contract(labels,centers=(0,3,9)):
    assert sum(centers)%3==0
    y=[(x,3*r,0) for x,r in zip(centers,labels)]
    w=[(sum(centers)//3,sum(labels),s) for s in (-1,-1,2)]
    w.extend((x,3*v,0) for x,r in zip(centers,labels) for v in (-1,0,1) if v!=r)
    outer=[sub(y[j],y[i]) for i,j in combinations(range(3),2)]
    outer.extend(sub(w[j],w[i]) for i,j in combinations(range(9),2)
                 if j>=3 and (i,j) not in ((3,4),(5,6),(7,8)))
    line={(i,j):sub(w[j],w[i]) for i in range(9) for j in range(9)}
    def mul(p,q,seq):
        for a,b,c in seq:
            q=times(q,a,b)
            if c:
                q=[v+c*u for v,u in zip(q,p)]
            p=times(p,a,b)
        return p,q
    p,q=mul([1]+[0]*6,[0]*7,outer)
    assert q==[0]*7
    # p already includes V3(y) and all needed inter-group Vandermonde factors
    val=sum(sign*mul(p,q,[line[e] for e in G])[1][6] for sign,G in graph)
    return prod(-2 if r==0 else 1 for r in labels)*val
def check(centers=(0,3,9)):
    assert len(graph)==420
    value=sum(contract(r,centers) for r in product((-1,0,1),repeat=3))
    print('centers:',centers,'graphs:',len(graph))
    print('integer:',value,'mod 65521:',value%65521)
    return value
if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    value=check()
    assert value==-300715246713916439091636246432102481920000000000
    # nonlinear check under relabeling of clusters, translation and scaling
    assert check((3,0,9))==-value
    assert check((6,0,-12))==(-2)**66*value
    print('SPIN3 PAIR PASS')
