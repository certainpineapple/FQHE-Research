"""Exact finite columns needed at two triple centers. Python + NumPy only.
The disk matrices are reconstructed by rank/disk_verify.py or read here after that check.
"""
from pathlib import Path
from itertools import combinations,permutations
from collections import defaultdict
from math import prod,comb
import json
import numpy as np
P=65521
def pivots(A):
    b={}
    for i,x in enumerate(A):
        y=x.astype(np.int64)%P
        while y.any():
            j=int(np.argmax(y!=0))
            if j not in b:
                b[j]=y*pow(int(y[j]),-1,P)%P
                break
            y=(y-y[j]*b[j])%P
    return b
def null(A):
    D=pivots(A)
    cols=A.shape[1]
    f=sorted(set(range(cols))-D.keys())
    K=np.zeros((cols,len(f)),np.int64)
    for i,j in enumerate(f): K[j,i]=1
    for j in sorted(D,reverse=True):K[j]=(-D[j]@K)%P
    if np.any(A@K%P):raise ArithmeticError
    return K
def data(t):
    stem=Path(__file__).resolve().parent/'rank'/'local'/('disk_9_'+str(t))
    a=np.loadtxt(stem.with_suffix('.csv'),delimiter=',',skiprows=1,dtype=np.int64)
    G=a[:,:9].tolist()
    X=a[:,9:]
    d=json.loads(stem.with_suffix('.json').read_text('utf8'))
    L=np.array(d['right_kernel_as_rows'],dtype=object)
    if L.size and ((X.astype(object)@L.T).any() or len(pivots((L%P).astype('int64')))!=len(L)):raise ArithmeticError
    if len(pivots(X%P))+len(L)!=X.shape[1]:raise ArithmeticError
    return G,X%P
def readout(t):
    B,X=data(t)
    D=defaultdict(lambda:np.zeros(X.shape[1],np.int64))
    R=defaultdict(lambda:np.zeros(X.shape[1],np.int64))
    for a,w in zip(B,X):
        for i,b in enumerate(a):
            if b and (not i or a[i-1]<b-1):
                D[tuple(a[:i]+[b-1]+a[i+1:])]+=b*w
        if a[2]!=2: continue
        for i,j,k in combinations(range(3,9),3):
            x,y,z=a[i],a[j],a[k]
            u=tuple(a[3:i]+a[i+1:j]+a[j+1:k]+a[k+1:])
            R[u]+=w*((y-x)*(z-x)*(z-y)*(-1)**(i+j+k))
    Q=null(np.array(list(D.values()))%P)
    print('t, raw rows & columns, highest-weight dimension, contraction rank:',t,X.shape,len(pivots((X@Q)%P)),len(pivots(((np.array(list(R.values()))%P)@Q)%P)),flush=True)
    return R,Q
def expand(t):
    # V(x) * prod_i x_i^7(x_i-1)^7, multiplied by the desired rational shape.
    H=defaultdict(int)
    def val(c,x,y):return 0 if c<x or c>x+y else (-1)**(x+y-c)*comb(y,c-x)
    perms=list(permutations(range(3)))
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        if t==73:
            # [(b-a)^2 + (c-a)^2 - 4(b-a)(c-a)] = b^2+c^2-2a^2+2ab+2ac-4bc.
            terms=[(-2,2,0,0),(1,0,2,0),(1,0,0,2),(2,1,1,0),(2,1,0,1),(-4,0,1,1)]
            den=[(6,7),(7,6)]
        elif t==74:
            terms=[(1,2,0,0),(1,0,2,0),(-2,1,1,0)]
            den=[(7,7)]
        else:raise ValueError
        for v,d,e,f in terms:
            for q in perms:
                sg=(-1)**sum(a>b for a,b in combinations(q,2))
                for m,n in den:
                    for a in range(8):
                        for b in range(8):
                            for c in range(n+1):
                                g=[0,0,0]
                                g[i]=m+q[i]+d+c
                                g[j]=7+q[j]+e+a
                                g[k]=7+q[k]+f+b
                                if g[0]<g[1]<g[2]:
                                    H[tuple(g)]+=v*sg*(-1)**(14+n-c-a-b)*comb(n,c)*comb(7,a)*comb(7,b)
    return H
def verify(t):
    R,Q=readout(t)
    H=expand(t)
    keys=sorted(set(R)|set(H))
    Y=(np.array([R[g] for g in keys])%P)@Q%P
    col=np.array([H[g] for g in keys],dtype=np.int64)%P
    r0=len(pivots(Y))
    r1=len(pivots(np.column_stack([Y,col])))
    print('column rank before and after target:',r0,r1,flush=True)
    return r0,r1
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    assert verify(73)==(18,19)
    assert verify(74)==(31,31)
    print('PASS')
