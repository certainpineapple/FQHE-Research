"""Characteristic-zero readout consequences of a linear pencil of matrices."""
from spin import *
import json
from time import monotonic
def mats(e,h,M=7,limit=None):
    suffix='' if limit is None else f'_j{limit}'
    raw=json.loads(Path('cert',f'odd_{M}_{e}_{h}{suffix}.json').read_text(encoding='utf8'))
    return [fmpz_mat(raw[t]) for t in ('A','B','Y')]
def mod(X,p):
    return nmod_mat(X.nrows(),X.ncols(),[int(a%p) for a in X.entries()],p)
def stack(A,B,p):
    return nmod_mat(A.tolist()+B.tolist(),p)
def ker(A,p):
    U,d=A.nullspace()
    if d==0:return None
    n=U.nrows()
    return nmod_mat(n,d,[int(c) for row in U.tolist() for c in row[:d]],p)
def probe(e,h,p=65521):
    A,B,Y=[mod(U,p) for U in mats(e,h)]
    X=A+37*B
    print('sector',e,h,'ranks',X.rank(),B.rank(),stack(X,B,p).rank(),'W',Y.rank(),flush=True)
    for i in range(30):
        v=ker(B.transpose(),p)
        w=ker(X.transpose(),p)
        J=stack(v.transpose()*X,w.transpose()*B,p)
        if J.rank()==0:break
        K=ker(J,p)
        if K is None:break
        X=X*K;B=B*K;Y=Y*K
        print(i,'const',J.rank(),'X,B,stack',X.rank(),B.rank(),stack(X,B,p).rank(),'W',Y.rank(),flush=True)
    print('after',X.nrows(),X.ncols(),'X,B,stack',X.rank(),B.rank(),stack(X,B,p).rank(),'Y',Y.rank(),flush=True)

if __name__=='__main__':
    for e,k in [(10,3),(8,5)]:probe(e,k)
