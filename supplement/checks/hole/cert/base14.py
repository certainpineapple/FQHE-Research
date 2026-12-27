"""A small determinant check after retaining the high powers of electron 14."""
from functools import lru_cache
import numpy as np
import verify as v
from cert15 import null,P
import ctypes as ct
from pathlib import Path
F=27;n=13
lib=ct.CDLL(str(Path(__file__).resolve().parent/'spin.dll'))
def arr(t):
    return np.ctypeslib.ndpointer(t,flags='C_CONTIGUOUS')
lib.spin.argtypes=[ct.c_int]*5+[arr(np.uint32),arr(np.uint16),ct.c_int,ct.c_int,arr(np.uint32),arr(np.int32)]
@lru_cache(None)
def sector(t):
    L=np.load(v.here/f'p{t}.npz')
    B=L['B'].astype(np.uint32);X=L['X'].astype(np.int64)
    A=(1<<B).sum(1).astype(np.uint32)
    assert len(np.unique(A))==len(B) and (B.sum(1)==t).all()
    ind=B[:,-1]>F
    if ind.any():
        V=null(X[ind]);X=X@V%P
    return A[~ind],X[~ind]
def up(A,X):
    T=[]
    for b in range(F):
        I=(A>>b)&3==1
        T.append((A[I]+(1<<b),X[I]*(F-b)))
    B,I=np.unique(np.concatenate([t[0] for t in T]),return_inverse=True)
    Y=np.zeros((len(B),X.shape[1]),np.int64)
    np.add.at(Y,I,np.vstack([t[1] for t in T]))
    return B,Y%P
def rows(t,m=100):
    rng=np.random.default_rng(t+t)
    out=set()
    while len(out)<m:
        B=np.argpartition(rng.random((5000,F+1)),n,axis=1)[:,:n+1]
        out.update(((1<<B[B.sum(1)==t+F]).sum(1)).tolist())
    return np.array(sorted(out),np.uint32)
def check(t):
    A,X=sector(t)
    S=rows(t,250)
    Y=np.zeros((len(S),X.shape[1]),np.int32)
    d=F*n-2*t
    lib.spin(F,n,t,d,len(A),A,X.astype(np.uint16),X.shape[1],len(S),S,Y)
    Y=Y.astype(np.int64)
    print('primary',t,X.shape,len(v.piv(Y)),flush=True)
    if t==165:
        A1,X1=up(*sector(t-1))
        Y1=np.zeros((len(S),X1.shape[1]),np.int32)
        lib.spin(F,n,t,d+1,len(A1),A1,X1.astype(np.uint16),X1.shape[1],len(S),S,Y1)
        Y=np.column_stack((Y,Y1))
        print('all',t,Y.shape,len(v.piv(Y)),flush=True)
    return Y%P
if __name__=='__main__':
    for t in [164,165]:
        Y=check(t)
        assert Y.shape[1]=={164:3,165:11}[t] and len(v.piv(Y))=={164:3,165:8}[t];print('dimension upper bound',null(Y).shape[1],flush=True)
