"""Pure Python integer verifier: Slater coefficients, highest weights and descent."""
from itertools import combinations
from functools import lru_cache
from math import prod,comb
def coefficient(rows,ax,F=None):
    """Two Vandermonde permutations plus one permutation of the rows.
    F=None gives the affine falling-factorial basis. With F, a row of r=3
    is the extra highest-weight derivative; other rows use sphere formula (3).
    """
    n=len(rows)
    assert tuple(rows)==tuple(sorted(rows))
    assert sum(ax)==n*(n-1)+sum(d for d,r in rows)
    @lru_cache(None)
    def go(P,Q,R):
        t=n-R.bit_count()
        if not R:return 1
        m=0
        A,B,C=P,Q,R
        for k in range(t,n):
            m+=(A&-A).bit_length()-1+(B&-B).bit_length()-1+rows[(C&-C).bit_length()-1][0]-ax[k]
            if m>0:return 0
            A&=A-1;B&=B-1;C&=C-1
        x=ax[t];value=0
        for l,(d,r) in enumerate(rows):
            if not (R>>l)&1:continue
            b=x-d
            if b<0 or b>2*n-2:continue
            if F is None or r==3:w=prod(b-i for i in range(r))
            else:w=prod(x+j for j in range(1,r+1))*prod(F-x+j for j in range(1,3-r))
            if not w:continue
            for i in range(max(0,b-n+1),min(b+1,n)):
                j=b-i
                if not (P>>i&1 and Q>>j&1):continue
                a,b2=P^(1<<i),Q^(1<<j)
                parity=(P% (1<<i)).bit_count()+(Q% (1<<j)).bit_count()+(R% (1<<l)).bit_count()
                value+=(-1)**parity*w*go(min(a,b2),max(a,b2),R^(1<<l))
        return value
    v=go(*[(1<<n)-1]*3)
    go.cache_clear()
    return v
def run():
    low=((-2,2),(-1,1),(-1,2),(0,0),(0,1),(0,2))
    full=[(-3,3)]+sorted((a-r,r)for a in range(3)for r in range(3))
    vh=[(-3,3),(-2,2),(-1,1),(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0)]
    for name,rows,ax,F,goal in [
      ('three',[(0,0), (0,1), (0,2)],(0,2,4),None,16),
      ('triple',[(-2,2),(-1,1),(0,0)],(0,1,2),None,-132),
      ('six',low,(0,1,2,5,8,10),None,407952),
      ('seven',[(-3,3),*low],(0,1,2,3,7,10,12),None,-461615616),
      ('ten',full,(0,1,2,3,7,10,13,16,17,18),18,-29411115849828679680),
      ('residue5',vh[:5],(0,1,2,3,8),None,372672),
      ('residue10',vh,(0,1,2,3,8,11,13,16,19,22),None,745344)]:
        value=coefficient(rows,ax,F)
        print(name,value,flush=True);assert value==goal
    def weights(n,F):
        T=n*F//2
        B=[[0]*(T+1) for i in range(n+1)];B[0][0]=1
        for a in range(F+1):
            for j in range(n,0,-1):
                for t in range(a,T+1):B[j][t]+=B[j-1][t-a]
        return [B[n][l]-B[n][l-1] for l in range(T,0,-1)]
    M=weights(10,18)
    assert sum(d*(2*l+1)for l,d in enumerate(M))==comb(19,10)
    assert M[:5]==[5,32,37,66,70]
    assert sum(d*(2*l+1)for l,d in enumerate(M[:5]))==1378
    A=[0,0,0,0,2,7,13,20,29,39,50]
    def diffs(m):return [(3*m+1-k)*(A[k+1]+1-A[k])-k*(4*m-3)+2*A[k]for k in range(4,10)]
    assert diffs(4)==[6,5,4,9,9,9]
    assert [a-b for a,b in zip(diffs(5),diffs(4))]==[2,1,0,2,1,0]
    # U_k(q) <= bound iff kD-2q < (M-k)(bound+1-q), both sides affine.
    for k,q,b in [(9,39,50),(8,29,39),(7,20,29),(6,13,20),(5,7,13),(4,2,7),
                  (6,14,21),(5,8,14),(4,3,8),(3,0,3),(1,-2,-1),(2,-1,1)]:
        def gap(m):return (3*m+1-k)*(b+1-q)-k*(4*m-3)+2*q
        assert gap(5)>=gap(4)>0
    print('N=10 weights',M[:5],'descent',diffs(4),'all assertions passed')
if __name__=='__main__':run()
