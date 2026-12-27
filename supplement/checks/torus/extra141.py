"""Additional contraction of the 65 upper-bound columns in rank/v141all.npz.
Run after check141.py.  All numbers are exact integer residues.
"""
from pathlib import Path
from itertools import combinations
from collections import defaultdict
import numpy as np
P=65521

def certify():
    f=Path(__file__).resolve().parent/'rank'/'v141all.npz'
    with np.load(f) as data:
        B,X=data['B'],data['X']
    if B.shape!=(238500,12) or X.shape!=(238500,65):
        raise ValueError("wrong preceding rank computation")
    if X.min()<0 or X.max()>=P: raise ArithmeticError('invalid residues')
    print('Slater and column arrays',B.shape,X.shape,flush=True)
    # The worst possible sum is below 238500*84*28**3*65521 < 2**63.
    R=defaultdict(lambda:np.zeros(X.shape[1],np.int64))
    ids=np.flatnonzero(B[:,2]==2)
    for r in ids:
        b=tuple(int(z) for z in B[r])
        x=X[r].astype(np.int64)
        for i,j,k in combinations(range(3,12),3):
            a,c,d=b[i],b[j],b[k]
            u=b[3:i]+b[i+1:j]+b[j+1:k]+b[k+1:]
            R[u]+=x*((c-a)*(d-a)*(d-c)*(-1)**(i+j+k))
    print('Slater rows beginning with 012, contraction rows',len(ids),len(R),flush=True)
    pivots={}
    indices=[]
    for u,v in R.items():
        x=v%P
        while x.any():
            j=int(np.argmax(x!=0))
            if j not in pivots:
                pivots[j]=x*pow(int(x[j]),-1,P)%P
                indices.append(u)
                break
            x=(x-x[j]*pivots[j])%P
        if len(indices)==65: break
    if len(indices)!=65: raise ArithmeticError('E2 was not injective')
    A=[R[u].copy()%P for u in indices]
    det=1
    for i in range(65):
        k=next(k for k in range(i,65) if A[k][i])
        if i!=k:
            A[i],A[k]=A[k],A[i]
            det=-det
        det=det*int(A[i][i])%P
        A[i]=A[i]*pow(int(A[i][i]),-1,P)%P
        for k in range(i+1,65):
            A[k]=(A[k]-A[k][i]*A[i])%P
    assert len(ids)==8993 and len(R)==65108 and det==18025
    if not det: raise ArithmeticError('zero minor')
    target=f.parent.parent/'extra141_rows.csv'
    target.write_text(''.join(','.join(map(str,u))+'\n' for u in indices),encoding='ascii')
    print('rank',len(indices),'det modulo',P,det,'PASS',flush=True)

if __name__=='__main__':
    certify()
