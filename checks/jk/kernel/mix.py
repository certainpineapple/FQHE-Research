"""Merged six-body tests in the sum of the two local families; p=2."""
from propagate import *
def join(A,B):
    assert A.nrows()==B.nrows()
    if not A.nrows():return fmpz_mat(0,A.ncols()+B.ncols())
    return fmpz_mat([a+b for a,b in zip(A.tolist(),B.tolist())])
def cuts(A,n=None):
    if n is None:n=A.ncols()//2
    return sub(A,None,range(n)),sub(A,None,range(n,A.ncols()))
def delta(k):return base(k)-base(k-1)
@cache
def trip(k,e,l,typ):
    # For symmetric polynomial P, sum ordered coefficients at Y with multiplicity.
    b=base(k)+e-base(k-3)-l
    A=fmpz_mat(len(labels(k-3,l)),len(labels(k,e)))
    for a in range((b+2)//3,e+delta(k)+1):
        i=e+delta(k)-a
        for u in range((b-a+1)//2,min(a,i+delta(k-1),b-a)+1):
            v=b-a-u
            j=i+delta(k-1)-u
            if v<0:continue
            w=1 if a==v else 3 if a==u or u==v else 6
            A+=w*lin(k-2,j,l,typ,2)*lin(k-1,i,j,typ,2)*lin(k,e,i,typ,2)
    return A
def tr(A,k,e,l,q=1):
    def trans(typ):
        return trip(k,e,l,typ) if q==3 else lin(k,e,l,typ,2)
    n=len(labels(k-q,l)) if l>=0 else len(labels(k,e-1))
    D,J=cuts(A,n)
    return join(D*trans('D'),J*trans('J'))
def singlepart(k,e,j,b,q=1):
    l=e-1 if b==None else base(k)+e-b-base(k-q)
    if l<0 or (b!=None and b<0):return []
    A=joint(k if b==None else k-q,l,j-(q==3))
    if not A.nrows():return []
    return tr(A,k,e,-1 if b==None else l,q).tolist()
@cache
def joint(k,e,j):
    n=len(labels(k,e))
    d=base(k)+e
    if d<0:return fmpz_mat(0,2*n)
    if k==1:
        return fmpz_mat([[int(U[0][1]==0) for U in labels(k,e)]*2])
    if k==3 and j==1:
        if d==0:return joint(k,e,0)
        return rows(singlepart(k,e,j,None),2*n)
    V=singlepart(k,e,j,None)
    for q in ([1] if j==0 else [3] if k==3*j else [1,3]):
        for b in range(d-max(0,base(k-q)),(2*q*d+k-1)//k-1,-1):
            V+=singlepart(k,e,j,b,q)
    A=rows(V,2*n)
    if retained.cache_info().currsize>32000:cleanup()
    return A
def cutrows(k,e,j,alpha=None,gamma=None,pair=None,hw=False):
    d=base(k)+e
    V=singlepart(k,e,j,None) if hw else []
    for q,cap in [(1,alpha),(3,gamma)]:
        if cap is not None:
            for b in range(cap+(4*j if q==1 else 4*(k-3))+1,d-max(0,base(k-q))+1):
                V+=singlepart(k,e,j,b,q)
    if pair is not None:
        for a in range(pair//2+4*j+1,d-base(k-1)+1):
            for b in range(pair+8*j-a+1,d-a-base(k-2)+1):
                W=singlepart(k-1,d-a-base(k-1),j,b)
                if W:V+=tr(fmpz_mat(W),k,e,d-a-base(k-1)).tolist()
    return V
def remain(k,e,j,test):
    C=joint(k,e,j)
    K=fmpz_mat(test) if test else fmpz_mat(0,C.ncols())
    return [rank(stack(K,C))-rank(K)]
