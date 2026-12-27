"""Independent finite rank certificate for the order-39 obstruction.
Python 3.9+, standard library only. All operations are exact.
No inherited code, candidate vector or stored matrix is used.
"""
from collections import defaultdict
from itertools import combinations,permutations
from math import comb

def labels():
    # Keep every candidate, filtering both ends only by diagonal orders.
    bounds = [0,0,1,5,10,18,29,42,57,75,96]
    for a in combinations(range(22),10):
        if a[2]==2 or sum(a)!=96:
            continue
        if all(sum(a[:j]) >= bounds[j] and
               21*j-sum(a[-j:]) >= bounds[j] for j in range(1,10)):
            yield a

def derivative_and_residue(B):
    D=defaultdict(dict)
    S=defaultdict(dict)
    J8={}
    J63={}
    J44={}
    for col,a in enumerate(B):
        for j,v in enumerate(a):
            if v and (not j or v>a[j-1]+1):
                D[a[:j]+(v-1,)+a[j+1:]][col]=v
        if a[-1]==20:
            S[a[:-1]][col]=9
        if a[-1]!=21:
            continue
        for j,v in enumerate(a[:-1]):
            if j==8 or v+1<a[j+1]:
                S[a[:j]+(v+1,)+a[j+1:-1]][col]=21
        if a[:-1]==(0,1,4,5,8,11,13,15,18):
            J8[col]=1
        if a[:6]==(0,1,4,5,8,11):
            i,j,k=a[6:9]
            # determinant of the three binomial columns 0,1,4 at center 1
            J63[col]=(k-j)*comb(i,4)+(i-k)*comb(j,4)+(j-i)*comb(k,4)
        if a[:4]==(0,1,4,5) and a[8]==17:
            # two order-four quartets centered at 0 and 1; ninth exponent 17
            v=(0,1,4,5)
            s=0
            for perm in permutations(v):
                h=sum(perm[i]>perm[j] for i,j in combinations(range(4),2))
                k=(-1)**h
                for i in range(4): k*=comb(a[4+i],perm[i])
                s+=k
            J44[col]=s
    return sorted(D.values(),key=lambda r:(max(r),len(r))),list(S.values()),J8,J63,J44

def reduce_row(row,base,p,augment):
    r=dict(row)
    while r:
        j=max(r)
        w=r.pop(j)%p
        if not w: continue
        if j not in base:
            if augment:
                inv=-pow(w,-1,p)
                base[j]={i:(v*inv)%p for i,v in r.items() if v%p}
            return (j,w)
        for i,v in base[j].items():
            s=(r.get(i,0)+v*w)%p
            if s: r[i]=s
            elif i in r: del r[i]
    return None

def check(p):
    if not all(p%i for i in range(2,1+int(p**.5))): raise ValueError('not prime')
    B=list(labels())
    D,S,J8,J63,J44=derivative_and_residue(B)
    n=len(B)
    print('p, columns, D rows, S rows:',p,n,len(D),len(S),flush=True)
    base={}
    for row in D: reduce_row(row,base,p,True)
    print('D rank:',len(base),flush=True)
    if (n,len(base))!=(8899,8891): raise RuntimeError('Unexpected D rank')
    for row in S: reduce_row(row,base,p,True)
    print('D + S rank:',len(base),flush=True)
    if len(base)!=n-1: raise RuntimeError('Unexpected residue rank')
    for name,row in [('J8',J8),('J63',J63),('J44',J44)]:
        r=reduce_row(row,base,p,False)
        if not r: raise RuntimeError('Failed at '+name)
        print('additional row, free column (zero-based), entry, rank:',name,*r,n,flush=True)

if __name__=='__main__':
    check(65521)
    check(1000003)
    print('PASS')

