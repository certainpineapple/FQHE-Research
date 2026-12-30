"""I3 of the local three-layer paper, lines 536-540. Evaluate compressed
residual weights by connected components of the remaining edges,
rather than summing the full permutations over both components.
"""
from itertools import combinations,permutations
from collections import defaultdict
from math import prod,comb
P=65521
def block(size,want):
    pm=[list(range(24)),[0,1,10,19,4,5,14,23,8,9,18,3,12,13,22,7,16,17,2,11,20,21,6,15]]
    rings=[[v for v in seq if v!=2 and (size==23 or v!=6)] for seq in pm]
    window=lambda ring:[set((ring+ring)[i:i+4]) for i in range(size)]
    edge=lambda ring:{tuple(sorted(pair)) for pair in zip(ring,ring[1:]+ring[:1])}
    e,f=map(edge,rings)
    A,B=map(window,rings)
    assert max(len(a&b) for a in A for b in B)<=2
    assert all(sum(set(pair)<=a for pair in edges)<=1 for seq,edges in [(A,f),(B,e)] for a in seq)
    print('size',size,'window bounds',max(len(a&b) for a in A for b in B),max(sum(set(p)<=a for p in arcs) for seq,arcs in [(A,f),(B,e)] for a in seq))
    W=[(4*i,4*i+1) for i in range(6)]
    assert e&f==set(W)
    K=lambda a,b:2-int(tuple(sorted((a,b))) in e)-int(tuple(sorted((a,b))) in f)
    t=[a for a in rings[0] if a%4>1]
    assert all(sum(K(i,j) for i in w for j in v)==8 for w,v in combinations(W,2))
    c=[[sum(K(j,a) for j in w)-3 for a in t] for w in W]
    assert all(0<=x<=1 for row in c for x in row)
    adj=[(a,b) for a,b in combinations(t,2) if K(a,b)==1]
    tails=set(t)
    components=[]
    while tails:
        C={min(tails)}
        while True:
            Z=C|{x for a,b in adj if a in C or b in C for x in (a,b)}
            if C==Z:break
            C=Z
        components.append(sorted(C))
        tails-=C
    assert len(components)==2
    print('residual components',components)
    r=len(t);values=[20+j*j for j in range(r)]
    delta=prod((j-i)**2 for i,j in combinations(values,2))%P
    inv=[[pow(j-i,-1,P) if j!=i else 0 for j in values] for i in values]
    choices=list(combinations(range(6),3))
    wt=[[[prod(pow(v-int(i in S),c[i][t.index(a)],P) for i in range(6))%P for v in values] for a in t] for S in choices]
    # Fix a complete ordering of one connected component at a time.
    def partial(C):
        arcs=[(C.index(a),C.index(b)) for a,b in adj if a in C]
        while_list=[t.index(a) for a in C]
        tables=[[[q[i][v] for q in wt] for v in range(r)] for i in while_list]
        result={}
        import numpy as np
        V=np.array(tables,dtype=np.int64)
        iv=np.array(inv,dtype=np.int64)
        perm=np.array(list(permutations(range(len(C)))),dtype=np.int64)
        for file in combinations(range(r),len(C)):
            M=np.array(file)[perm]
            B=np.ones((len(M),len(choices)),dtype=np.int64)
            for j in range(len(C)):B=B*V[j,M[:,j]]%P
            for i,j in arcs:B=B*iv[M[:,i],M[:,j]][:,None]%P
            result[sum(1<<i for i in file)]=(B.sum(axis=0)%P).tolist()
        return result
    U,V=map(partial,components)
    total=delta*sum(sum(a*b for a,b in zip(value,V[((1<<r)-1)^mask])) for mask,value in U.items())%P
    print('doubled-pair normalizations 2^6 and 3!^2 removed, result',total)
    assert total==want
def minimal():
    for k,want in zip((3,6,7,8,9,10),(2,14,21,29,39,50)):
        exceptional=[]
        for a in range(k+1):
            for b in range(a,k-a+1):
                c=k-a-b
                d=comb(k,2)+sum(comb(x,2) for x in (a,b,c))-a-max(0,a-1)-max(0,b-1)
                if d<want:exceptional.append((a,b,c,want-d))
        print('order test',k,want,'require improvement (a,b,c,deficit)',exceptional)
minimal()
block(22,6271);block(23,3801)
