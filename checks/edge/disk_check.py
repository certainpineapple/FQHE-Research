"""Disk angular-momentum characters. Standard library, exact integer arithmetic.
Run from the distribution directory. 'direct' imports finite.py to compute
ranks directly from highest-weight equations, separately from character sums.
"""
from math import isqrt,comb,prod
from functools import lru_cache
from itertools import combinations_with_replacement as cwr,combinations
from fractions import Fraction
import sys
from pathlib import Path
@lru_cache(None)
def partitions(seq,R):
    a=[1]+[0]*R
    for h in seq:
        for j in range(1,min(h,R)+1):
            for k in range(j,R+1):a[k]+=a[k-j]
    return a
def add(y,offset,seq):
    assert offset>=0
    R=len(y)-1
    if offset>R:return
    for k,v in enumerate(partitions(tuple(sorted(min(R,l)for l in seq)),R-offset)):y[offset+k]+=v
def nrg(i,N):
    v=i*i-2*i+(N%2)
    assert v%4==0
    return v//4
def finite(N,R):
    G,S,P,Z,I,C,H=[[0]*(R+1)for _ in range(7)]
    for l in range(N//3+1):
        for v in range((N-3*l)%2,N-3*l+1,2):
            b=(N-3*l-v)//2
            for p in range(b//2+1):
                a=b-2*p
                d=((l+v)**2+2*(v-l)+(N%2))//4+p*a
                add(S,d,[l,v,p,a]);add(G,d+p*(p-1+l),[l,v,p,a])
                if not p:add(C,d,[l,v,p,a])
            add(Z,l*(l-1)+nrg(l-v,N),[l,v,b])
    for p in range(N//4+1):
        for a in range((N-4*p)//2+1):
            v=N-4*p-2*a
            add(I,p*(p-1)+nrg(2*p+2*a-v,N),[p,a,v])
            if p==0:add(P,nrg(4*a-N,N),[a,v])
    for b in range(N+1):add(H,nrg(2*b-N,N),[N-b,b])
    return G,S,P,Z,I,C,H
def stable(N,R):
    G,S,P,Z,I=[[0]*(R+1)for _ in range(5)]
    L=1+isqrt(1+4*R)
    for u in range(-L,L+1):
        if (N+u)%2:continue
        off=nrg(u,N)
        add(G,off,[R,R])
        if (N+u)%4==0:add(P,off,[R,R])
        for p in range(L//2+1):
            if (N+u-2*p)%4==0:add(I,p*(p-1)+off,[R,R,p])
    for j in range(L//2+1):
        for d in range(-L,L+1):
            v=j-d
            if v>=0 and (3*j+v-N)%2==0:add(Z,j*(j-1)+nrg(d,N),[R,j,v])
    S=[a+b for a,b in zip(G,P)]
    return G,S,P,Z,I
def graph():
    W=((6,0,2,1),(0,2,1,2),(2,1,4,0),(1,2,0,4))
    H=(1,1,1,1),(1,1,0,0),(0,1,0,0)
    d=[min(sum(W[a][b]for a,b in combinations(s,2)) for s in cwr(range(4),r))for r in [3,4,5]]
    assert d==[2,6,11]
    assert [[sum(a*W[i][j]*b for i,a in enumerate(x)for j,b in enumerate(y))for x in H]for y in H]==[[28,14,5],[14,8,2],[5,2,2]]
    l=[min(2*comb(i,2)+2*comb(r-i,2)+i*(r-i)-min(2*i,r-i) for i in range(r+1))for r in [3,4,5]]
    assert l==d
def direct(N,R):
    from finite import translation,mult
    G,S,_,Z,I,C,H=finite(N,R)
    tvals=[(7,2),(2,3),(0,1),(1,0),(1,1),(3,1)]
    baseline=(3*N*(N-2))//4
    def basis(d,head=(),sm=0):
        if len(head)==N:
            if sm==d:yield head
            return
        j=len(head)+1
        low={3:2,4:6,5:11,6:18}.get(j,0)
        a=max(head[-1] if head else 0,low-sm)
        for i in range(a,(d-sm)//(N-j+1)+1):
            yield from basis(d,head+(i,),sm+i)
    totals=[0]*len(tvals)
    print('N',N,'degree raw size; dimensions Jain, 2/3, 0, infinity, 1, 3; generic upper, special upper',flush=True)
    # all smaller degrees are empty by the proven lower bounds
    for j in range(R+1):
        B=list(basis(baseline+j))
        rows=translation(B)
        for h,(u,v) in enumerate(tvals):
            vals=(-12*u*u+52*u*v-40*v*v,3*u*u+12*u*v-8*v*v,u*u)
            totals[h]+=mult(B,rows,vals)
        print(j,len(B),totals,G[j],S[j],flush=True)
        assert totals[2]==Z[j] and totals[3]==I[j]
        for k in (0,1,4,5):
            assert C[j]<=totals[k]<=(S[j] if k==1 else G[j])
def check(R):
    graph()
    L=1+isqrt(1+4*R)
    for N in range(4*R+3+5*L,4*R+7+5*L):
        st=stable(N,R)
        fn=finite(N,R)
        assert fn[:5]==st and st[0]==fn[5]==fn[6]
        print('N',N,'mod 4',N%4,'R',R,flush=True)
        for label,y in zip(['regular','special','paired','zero','infinity'],st):print(label,*y,flush=True)
if __name__=='__main__':
    if 'direct' in sys.argv:
        for i in range(2,len(sys.argv),2):direct(int(sys.argv[i]),int(sys.argv[i+1]))
    else:check(int(sys.argv[1]) if len(sys.argv)>1 else 12)
