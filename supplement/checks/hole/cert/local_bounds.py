"""Four local lower bounds with no per-electron global flux assumed.
For each sorted mark list use the single-variable bound from Chapter 2.
"""
from itertools import combinations_with_replacement as cm, groupby, product
from collections import defaultdict
import numpy as np
from residues import orders,slots,cp,rawker
def minq(i,l):
    if not l:return (0,0,0,2,4,8,11)[i]
    return (0,-2,-2,-1,2,7 if l==1 else 8,14)[i]
def basis(u,d,alpha):
    k=len(u); w=tuple(orders[r] for r in u); z=tuple(slots[r]for r in u)
    W=sum(w)
    deg=d+k*(k-1)-(k-2)*W
    cap=[alpha+2*k-2-W-(k-3)*w[i]+((u[i] in (1,2))) for i in range(k)]
    groups=[list(g) for _,g in groupby(range(k),key=lambda i:u[i])]
    lo=[[]for i in range(k)]
    for counts in product(*(range(len(g)+1) for g in groups)):
        I=tuple(t for g,c in zip(groups,counts)for t in g[:c])
        i=len(I);L=sum(z[t]for t in I);V=sum(w[t]for t in I)
        if not i or i==k:continue
        h=i*(i-1)+(2-i)*V+minq(i,L)
        if h>0:lo[I[-1]].append((I[:-1],h))
    def step(a,r):
        p=len(a)
        if p==k:
            if not r:yield a
            return
        left=a[-1]if p and u[p-1]==u[p]else 0
        for I,L in lo[p]:left=max(left,L-sum(a[t]for t in I))
        for b in range(max(left,r-sum(cap[p+1:])),min(r,cap[p])+1):yield from step(a+(b,),r-b)
    B=list(step((),deg))
    M=defaultdict(list)
    for j,a in enumerate(B):
        for g in groups:
            for i in g:
                if not a[i] or (i>g[0] and a[i]==a[i-1]):continue
                b=cp(a,i)
                M[b].append((j,a[i]*sum(b[t]==b[i]for t in g)))
    K=rawker(M.values(),len(B))
    return B,K
from pathlib import Path
from five import solve as five_solve, pack,Int,ct,P
from blocks import mm
from cert15 import null
lib=ct.CDLL(str(Path(__file__).resolve().with_name('jets6.dll')))
lib.jet_rows.argtypes=[ct.c_int,ct.c_int,Int,ct.c_int,Int,Int]
lib.jet_rows.restype=None
def six_solve(j=3,d=14,a=6,n=57,s=4):
    data=[];labels=0
    for u in cm(range(4),6):
        if sum(slots[i]for i in u)!=j:continue
        B,X=basis(u,d,a)
        labels+=len(B)
        if not X.shape[1]:continue
        data.append((np.array([u]+B,np.int32),X))
    count=sum(V.shape[1]for A,V in data)
    Q=np.eye(count,dtype=np.int64)
    print('j,d',j,d,'monomials, TI',labels,count,flush=True)
    for l in (3,2):
        if not Q.shape[1]:break
        rng=np.random.default_rng(3015+15*j+d)
        Z,checks=pack(l,n)
        rows=[]
        for rep in range(s):
            Y=rng.integers(1,P,(1,17),dtype=np.int32).repeat(n,0)
            Y[:,:3]=Z[:,:3];Y[:,6:9]=Z[:,5:8]
            assert len(set(Y[0,3:6]))==3
            I=[]
            for A,V in data:
                W=np.zeros((3*n,len(V)),np.int32)
                lib.jet_rows(l,n,Y,len(V),A,W)
                I.append(mm(W,V))
            rows.append(np.column_stack(I))
            print('block',l,rep,'done',flush=True)
        U=np.stack(rows).reshape(s,3,n,count)
        print('l',l,end=' ')
        for t,(I,M) in enumerate(checks):
            R=(U[:,t]-M@U[:,t,I,:]).reshape(s*n,count)%P
            Q=mm(Q,null(mm(R,Q)))
            print(t-1,Q.shape[1],end=' ',flush=True)
        print(flush=True)
    return Q.shape[1]

if __name__=='__main__':
    for j,d,a in [(3,7,5),(3,8,6),(4,8,5)]:
        print('k=5, alpha<=',a,flush=True)
        dim=five_solve(j,d,lambda u,t: basis(u,t,a))
        assert not dim,(j,d,dim)
    print('k=6, alpha<=6',flush=True)
    assert six_solve()==0
    print('All four local exclusions proved.',flush=True)
