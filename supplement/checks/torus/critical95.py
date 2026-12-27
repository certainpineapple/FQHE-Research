"""The saturated torus 9+1 test at electron degree 95.
Use only the integer 9-particle disk table and rank/check11.py output.
All arrays in this file, except the integer disk representation, are mod 65521.
"""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import sys,os
os.environ['OPENBLAS_NUM_THREADS']='1'
root=Path(__file__).resolve().parent/'rank'
sys.path.insert(0,str(root))
import numpy as np
import blocks as b
import verify as v
from cert15 import null
P=v.P
def impose_residue(B,X):
    C=defaultdict(lambda:np.zeros(X.shape[1],np.int64))
    for m,x in zip(B,X):
        if m[9]==20:
            C[m[:-1]]+=9*x
        if m[9]==21:
            for i in range(9):
                if i==8 or m[i]+1<m[i+1]:
                    C[m[:i]+(m[i]+1,)+m[i+1:-1]]+=21*x
    V=np.array(list(C.values()))%P
    return X@null(V)%P
def impose_ten(B,X):
    rows=np.loadtxt(root/'test_rows.csv',dtype=int,delimiter=',')
    Y0=np.load(root/'ycert.npy',allow_pickle=True)
    J=np.loadtxt(root/'d1095_null.csv',delimiter=',',dtype=np.int64).T
    assert Y0.shape==(366,261) and J.shape==(261,15)
    assert not (Y0@J.astype(object)).any() and len(v.piv(J.T))==15
    Y=(Y0%P).astype(np.int64)
    I=v.piv(Y.T)
    assert len(I)==246
    C=Y[:,I]
    D={a:i for i,a in enumerate(B)}
    V=np.zeros((len(rows),X.shape[1]),np.int64)
    for i,a in enumerate(rows):
        if tuple(a) in D:V[i]=X[D[tuple(a)]]
    K=null(np.column_stack([V,-C])%P)
    return X@K[:X.shape[1]]%P
def restrict_two(B,X):
    E=defaultdict(lambda:np.zeros(X.shape[1],np.int64))
    for a,w in zip(B,X):
        if a[2]!=2:continue
        for i,j,k in combinations(range(3,10),3):
            c,d,e=a[i],a[j],a[k]
            u=a[3:i]+a[i+1:j]+a[j+1:k]+a[k+1:]
            if u[0]>=7:continue
            E[u]+=w*((d-c)*(e-c)*(e-d)*(-1)**(i+j+k))
    W=np.array(list(E.values()))%P
    return W
def run():
    if not __debug__:raise RuntimeError('run without -O')
    low=[0,0,1,3,8,16,27,40,56,74,95]
    B=b.labels(10,21,95,low)
    assert len(B)==10430
    X,offsets,entries=b.derivative(B)
    X=X.astype(np.int64)
    z=X[entries[:,0]]*entries[:,1,None]
    assert not np.any(np.add.reduceat(z,offsets[:-1],axis=0)%P)
    del z,offsets,entries
    sizes=[len(B),X.shape[1]]
    print('labels and derivative kernel',sizes,flush=True)
    X=impose_residue(B,X)
    sizes.append(X.shape[1])
    X=b.local_tests(B,21,X,[(9,74)])
    sizes.append(X.shape[1])
    X=b.local_tests(B,21,X,[(8,56)])
    sizes.append(X.shape[1])
    X=impose_ten(B,X)
    sizes.append(X.shape[1])
    print('after S, 9, 8, 10',sizes[2:],flush=True)
    E=restrict_two(B,X)
    sizes.append(null(E).shape[1])
    print('two-triple low rows',E.shape,'rank',len(v.piv(E)),flush=True)
    assert sizes==[10430,135,59,45,45,17,0]
    print('PASS',sizes,flush=True)
if __name__=='__main__':run()
