"""Local checks for the derivative of the marked matching on the torus."""
from pathlib import Path
import sys,os
os.environ['OPENBLAS_NUM_THREADS']='1'
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here/'rank'))
from collections import defaultdict
from itertools import combinations
from math import comb
import numpy as np
import verify as v
import verify_all as va
from flint import fmpz_mat
import blocks as b
P=v.P
lo=[0,0,1,3,9,17,28,42,57,75]
def exact_matrix(n):
    t=lo[n]
    G=[a for a in v.configurations(n,t,t) if all(sum(a[:i])>=v.low(i) for i in range(1,n))]
    ops=va.labels(n,t-v.low(n))
    print('exact',n,len(G),len(ops),flush=True)
    target=here/('derivative_disk_%d.npz'%n)
    if target.is_file():
        with np.load(target,allow_pickle=True) as f:
            if G==list(map(tuple,f['G'].tolist())):return G,f['Y']
    parts=[]
    tmp=here/'rank'/'jet_progress'
    tmp.mkdir(exist_ok=True)
    for i in range(0,len(G),64):
        p=tmp/('chunk_%d_%04d.npy'%(n,i))
        if p.exists():
            Z=np.load(p,allow_pickle=True)
        else:
            Z=v.exact(n,G[i:i+64],ops)
            stage=p.with_suffix('.tmp')
            with stage.open('wb') as f:np.save(f,Z)
            stage.replace(p)
        parts.append(Z)
        print('disk row progress',n,i+len(Z),len(G),flush=True)
    Y=np.vstack(parts)
    np.savez(target,G=np.array(G),Y=Y)
    print('generated',n,Y.shape,flush=True)
    return G,Y
def raw(n):
    B=b.labels(n,lo[n]-lo[n-1],lo[n],lo)
    W=b.derivative(B)[0].astype(np.int64)
    print('low TI',n,len(B),W.shape,flush=True)
    return B,W
def e2(B,X):
    R=defaultdict(lambda:np.zeros(X.shape[1],dtype=X.dtype))
    for a,w in zip(B,X):
        if a[2]!=2:continue
        for i,j,k in combinations(range(3,len(a)),3):
            x,y,z=a[i],a[j],a[k]
            u=a[3:i]+a[i+1:j]+a[j+1:k]+a[k+1:]
            R[u]+=w*((y-x)*(z-y)*(z-x)*(-1)**(i+j+k))
    return np.array(list(R.values()),dtype=X.dtype) if R else np.zeros((0,X.shape[1]),dtype=X.dtype)
def rank(A):
    if A.shape[0]==0 or A.shape[1]==0:return 0
    return fmpz_mat(A.tolist()).rank()
def check(n):
    B,W=raw(n)
    E=e2(B,W)
    r=W.shape[1]-len(v.piv(E%P))
    print('V upper',r,flush=True)
    G,X=exact_matrix(n)
    allcols=rank(X)
    V=set(B)
    extra=np.array([i for i,g in enumerate(G) if g not in V],int)
    D=defaultdict(lambda:np.zeros(X.shape[1],dtype=object))
    for g,w in zip(G,X):
        for i,x in enumerate(g):
            if x and (not i or g[i-1]+1<x):
                D[g[:i]+(x-1,)+g[i+1:]]+=w*x
    C=np.vstack([X[extra],np.array(list(D.values()),dtype=object)])
    U=rank(C)
    J=rank(np.vstack([C,e2(G,X)]))
    print(n,'raw rank',allcols,'TI low rank',allcols-U,'ker E2 rank',allcols-J,'desired',W.shape[1],r,flush=True)
    assert (len(G),X.shape[1],allcols,W.shape[1],r)=={5:(11,11,4,1,1),6:(49,24,12,2,2),8:(950,100,78,6,5),9:(4110,189,168,13,10)}[n]
    assert allcols-U==W.shape[1] and allcols-J==r
    return True
if __name__=='__main__':
    for n in (5,6,8,9):
        print('FULL CONTAINMENT',n,check(n),flush=True)

