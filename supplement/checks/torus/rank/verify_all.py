"""Finite checks for the 15-body construction. No external matrices."""
import sys,os,subprocess
from pathlib import Path
from functools import lru_cache
from math import comb
import numpy as np
import existence,boundary,singlet

if not __debug__:raise RuntimeError('Use Python without -O')
P=65521
assert all(P%a for a in range(2,257))
home=Path(__file__).resolve().parent
exe=home/('certificate.exe' if os.name=='nt' else 'certificate')

def rank(V):
    X=V%P
    h=0
    for i in range(X.shape[1]):
        q=np.flatnonzero(X[h:,i])
        if not len(q):continue
        j=h+q[0]
        X[[h,j]]=X[[j,h]]
        X[h]=X[h]*pow(int(X[h,i]),-1,P)%P
        X[h+1:]=(X[h+1:]-X[h+1:,i,None]*X[h])%P
        h+=1
    return h

@lru_cache(None)
def labels(n,e):
    d=[(a,r)for a in range(-2,n//3+e+2)for r in range(3)if a+r>=0]
    def rec(i,t,left):
        if i==n:
            if left==0:yield ()
            return
        for a in range(t,len(d)):
            l=left+d[i][0]-d[a][0]
            if l<0:break
            for u in rec(i+1,a+1,l):yield (d[a],)+u
    return list(rec(0,0,e))

def ward(n,e):
    # Independent relations from the polynomial vector fields, as in the proof.
    count=0
    for x in range(n+1):
        for z in range(n-x+1):
            y=n-x-z
            t=comb(x,2)+comb(y,2)+comb(z,2)-y-2*z-boundary.dmin(n)
            u=e-t-z+1
            if u<0:continue
            assert u in (0,1) and x>=1 and z>=1 and y>=3
            count+=1 if u==0 else 4
    return count

@lru_cache(None)
def sample(n,j,e,extra=False):
    # stdout contains rows of the row span at e. The first line is the column order.
    # stderr reports ranks for each excess, obtained simultaneously.
    b=5 if e>=2 or n-3*j==2 and e==1 else 3
    proc=subprocess.run([str(exe),str(n),str(b),str(j),str(int(extra)),str(e)],capture_output=True,text=True,check=True)
    stats=proc.stderr.splitlines()[-1].split()
    assert int(stats[0])==n
    counts=[int(x.split('/')[0]) for x in stats[1:]]
    R=proc.stdout.splitlines()
    hdr=list(map(int,R[0].split()))
    a=[(d,r)for d in range(-2,n//3+e+2)for r in range(3)if d+r>=0]
    ids=[(f<<60)+sum(1<<a.index(x)for x in v)for f in range(4 if extra==2 else int(extra)+1)for v in labels(n,e-min(f,2))]
    assert len(set(hdr))==len(hdr) and len(set(ids))==len(ids)
    X=np.zeros((len(R)-1,len(ids)),np.int64)
    if len(R)>1:X[:,[ids.index(w)for w in hdr]]=np.array([list(map(int,row.split()))for row in R[1:]],dtype='int64')
    assert len(X)==counts[e] and rank(X)==len(X)
    return counts,X

@lru_cache(None)
def gamma(n,e,r=0):
    a=labels(n-3,e+r)
    b=labels(n,e)
    G=[boundary.contract(t,r) for t in b]
    assert all(set(g).issubset(a)for g in G)
    assert all(v==int(v) for g in G for v in g.values())
    return np.array([[int(g.get(t,0))%P for g in G] for t in a],dtype='int64')

def elementary(n,j,e):
    ranks=sample(n,j,e)[0][:e+1]
    dims=[len(labels(n,i))for i in range(e+1)]
    losses=[ward(n,i)for i in range(e+1)]
    print('E',n,j,'rank',ranks,'columns',dims,'Ward',losses,flush=True)
    assert all(a==b-c for a,b,c in zip(ranks,dims,losses,strict=True))
def block(*arrs):
    X=np.zeros((sum(len(a) for a in arrs),sum(a.shape[1] for a in arrs)),dtype='int64')
    i=j=0
    for a in arrs:
        X[i:i+len(a),j:j+a.shape[1]]=a
        i+=len(a);j+=a.shape[1]
    return X

def joint(k,j,e,m=0,beta=1):
    # All products by symmetric polynomials of degree <= m on the free electrons.
    n=k+3*j
    deg=[0,1,2,2][:m+1 if m<2 else 4]
    E=block(*(sample(n,j+1,e-i)[1]for i in deg)) if k>=3 else np.zeros((0,len(labels(n,e))),dtype='int64')
    Q=[]
    for r in range(beta):
        G=block(*(gamma(n,e-i,r)for i in deg))
        T=sample(n-3,j-1,e+r,m)[1]
        Q.append(T@G%P)
    V=np.vstack([E,*Q])
    a=rank(V)
    b=sum(ward(n,e-i)for i in deg)
    print('Joint',k,j,e,'multipliers',m,'decay',beta,'rank E/constant/stack',len(E),rank(Q[0]),a,'columns/Ward',V.shape[1],b,flush=True)
    assert a+b==V.shape[1]

def induction():
    from math import ceil
    D={(2,3):-1,(2,4):-1,(3,2):0,(3,3):1,(3,4):1,(4,2):3,(4,3):5,
       (5,2):9,(5,3):10,(6,1):14,(6,2):15,(6,3):15,(7,1):22,(7,2):24,
       (8,1):31,(8,2):31,(9,0):39,(9,1):40,(9,2):41,(10,0):51}
    for k,j0,want in [(3,2,1),(4,2,4),(5,2,9),(6,1,15),(7,1,22),(8,1,30),(9,0,40),(10,0,51)]:
        for j in range(j0,2*k+1):
            if (k,j) not in D:
                m=min(D[k-1,l]for l in range(max(0,j-2),min(j,2*k-2)+1))
                v=max(ceil((k*m+j)/(k-2)),ceil((k*m+j*D[k,j-1])/(k+j-2)))
                if (k,j)==(5,4):
                    # For degree 8 the two removed poles leave (4,2) with decay >= 2.
                    assert v==8 and D[5,3]>=10 and D[4,3]>=4 and D[4,4]>=4
                    assert 2*8>5*(8-4)-4*2
                    v=9
                D[k,j]=v
            assert D[k,j]>=want or (k,j)in [(3,2),(4,2),(6,1),(9,0)]
        print('k',k,'j from',j0,'bounds',[D[k,j] for j in range(j0,2*k+1)])
        if k==9:
            # By the global sphere argument, for M>=12, 9*D-78 < 12*(M-9).
            assert 9*(-4)-78 < -9*12
            D[9,0]=40

def run():
    existence.run()
    for t in [(9,1,3),(9,2,2),(10,1,4),(10,2,2),(11,2,4),(11,3,1),
              (12,2,4),(12,3,2),(13,3,3),(14,3,4),(14,4,1),(15,3,5),(15,4,2)]:
        elementary(*t)
    for t in [(2,3,0),(2,4,0),(3,2,0),(3,3,0),(3,3,1,1),(3,4,0),(3,4,1,1),
              (4,2,0),(4,2,1,1,2),(4,3,0),(4,3,1,1),(4,3,2,2),
              (5,2,2),(5,3,2),(5,3,3,1),(6,2,3),(6,3,3),(7,1,3),(7,2,4),(7,2,5,1)]:
        joint(*t)
    induction()
    boundary.test()
    singlet.run()
    print('All finite checks passed.')
if __name__=='__main__':run()
