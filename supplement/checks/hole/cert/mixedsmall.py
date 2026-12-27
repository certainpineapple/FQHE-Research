from itertools import combinations, combinations_with_replacement as cm, accumulate
from math import comb
import numpy as np
from collections import defaultdict
from cert15 import null,P
def basis(k,j,d,a,c,q,pole=2,alt=1,high=None):
    # numerator, times Delta(X)^alt
    g=comb if alt else lambda n,r:0
    uy,ux=c+pole*k,a+pole*j+alt*(k-1)
    t=d+pole*k*j+alt*comb(k,2)
    V=defaultdict(list)
    for y in cm(range(uy+1),j):
        V[sum(y)].append((y,[0]+list(accumulate(y))))
    G=[]
    for x in (combinations if alt else cm)(range(ux+1),k):
        sx=[0]+list(accumulate(x))
        for y,sy in V[t-sx[-1]]:
            if all(sx[i]+sy[l]>=v+g(i,2)+pole*i*l for (i,l),v in q.items()):
                if high is not None and not high(x,y,sx,sy):continue
                G.append(x+y)
    return G
def der(B,k,alt=1):
    E=defaultdict(dict)
    for j,m in enumerate(B):
        for i,p in enumerate(m):
            if not p:continue
            s,t=(0,k)if i<k else(k,len(m))
            if i>s and m[i-1]>=p-int(i<k and alt):continue
            b=m[:i]+(p-1,)+m[i+1:]
            E[b][j]=p*(1 if i<k and alt else b[s:t].count(p-1))
    T=np.zeros((len(E),len(B)),np.int64)
    for i,r in enumerate(E.values()):
        for j,x in r.items():T[i,j]=x
    return null(T)
if __name__=='__main__':
    for p in [2]:
        q={(1,i):-2 for i in range(1,5)}
        q.update({(2,i):-1 for i in range(1,5)})
        q.update({(3,0):2,(3,1):2,(3,2):2,(3,3):2})
        B=basis(3,4,1,2,-1,q,p)
        print('p',p,len(B),flush=True)
        assert len(B)==1702
        X=der(B,3)
        print(X.shape);assert X.shape==(1702,0)
        if X.shape[1]:
            for a,x in zip(B,X):
                if x.any() and a[0]==0:print(a,x)
