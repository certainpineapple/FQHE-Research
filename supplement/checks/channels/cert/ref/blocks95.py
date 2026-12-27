"""Integer witnesses for the 22 and 23 vertex building blocks. No project modules."""
from itertools import combinations, permutations
from math import prod, comb, factorial
if not __debug__:raise RuntimeError("Enable assertions")
pos=tuple(range(24))
neg=(0,1,10,19,4,5,14,23,8,9,18,3,12,13,22,7,16,17,2,11,20,21,6,15)
P=65521
def edges(a):return {frozenset([i,j]) for i,j in zip(a,a[1:]+a[:1])}
def lists4(a):return [set((a+a)[j:j+4]) for j in range(len(a))]
def check(k):
    omit={22:(2,6),23:(2,),24:()}[k]
    a=tuple(x for x in pos if x not in omit)
    b=tuple(x for x in neg if x not in omit)
    assert set(a)==set(b) and len(set(a))==len(a)==len(b)==k
    M,N=edges(a),edges(b)
    assert max(len(t&u) for t in lists4(a) for u in lists4(b))<=2
    for seq,E in [(a,N),(b,M)]:
        assert all(sum(e<=t for e in E)<=1 for t in lists4(seq))
    W=[(4*j,4*j+1) for j in range(6)]
    assert M&N==set(map(frozenset,W))
    R=[(i,) for i in a if i%4>=2]
    def h(L,T):
        return sum(2-int(frozenset([x,y]) in M)-int(frozenset([x,y]) in N) for x in L for y in T)
    assert all(h(w,u)==8 for w,u in combinations(W,2))
    assert all(h(w,r) in (3,4) for w in W for r in R)
    H=[[h(x,y) if x!=y else 0 for y in R] for x in R]
    # The graph of exponent-one differences has two connected components.
    A={0}
    for _ in range(len(R)):
        A.update([j for i in A for j,v in enumerate(H[i]) if v==1])
    B=set(range(len(R)))-A
    assert sorted((len(A),len(B)))=={22:[5,5],23:[5,6],24:[6,6]}[k]
    assert all(H[i][j]==2 for i in A for j in B)
    A,B=tuple(sorted(A)),tuple(sorted(B))
    Y=tuple(20+i*i for i in range(len(R)))
    choices=list(combinations(range(6),3))
    wts=[]
    for S in choices:
        w=[int(j in S) for j in range(6)]
        wts.append([{y:prod((y-v)**(h(r,W[j])-3) for j,v in enumerate(w)) for y in Y} for r in R])
    def value(C,values):
        idx=[(i,j,H[C[i]][C[j]]) for i,j in combinations(range(len(C)),2)]
        result=[0]*len(choices)
        for perm in permutations(values):
            # Orientation is from the later index to the earlier one.
            within=prod((perm[j]-perm[i])**e for i,j,e in idx)
            for s,V in enumerate(wts):
                z=within
                for j,i in enumerate(C):z*=V[i][perm[j]]
                result[s]+=z
        return result
    ans=0
    for y in combinations(Y,len(A)):
        t=tuple(z for z in Y if z not in y)
        v=value(A,y)
        u=value(B,t)
        ans+=prod((z-j)**2 for z in t for j in y)*sum(i*j for i,j in zip(v,u))
    print('block',k,'S-components',A,B,'integer',ans,flush=True)
    print('residue',ans%P,flush=True)
    assert ans%P=={22:6271,23:3801,24:29244}[k]
    return ans
def exceptions():
    bad=[]
    for a in range(6):
        for b in range(a,11-a):
            c=10-a-b
            q=45+comb(a,2)+comb(b,2)+comb(c,2)-a-max(0,a-1)-max(0,b-1)
            if q<50:bad.append((a,b,c,q))
    assert bad==[(3,4,3,49),(4,4,2,48)]
    print('exceptions',bad)
if __name__=='__main__':
    exceptions()
    for k in (22,23):check(k)
    print('cutoff checks passed')
