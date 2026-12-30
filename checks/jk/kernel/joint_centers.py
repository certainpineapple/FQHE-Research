"""Joint low orders for the two-triple test and the 15-electron endpoint.
Only the 14-variable column below is used in the formal comparison lift."""
from recovery import *
def fusion(l,e,j):
    A=joint(l,e,j)
    assert A.nrows()==rank(A)==2*len(labels(l,e))
    print('fusion',l,base(l)+e,j,rank(A))
def decay(l,e,j):
    V=cutrows(l,e,j,None,-1,None,True)
    A=joint(l,e,j)
    assert rank(fmpz_mat(V))==rank(A)==2*len(labels(l,e))
    print('decay',l,base(l)+e,j,rank(A))
if __name__=='__main__':
    assert __debug__
    fusion(9,0,2)
    for e in (0,1):
        fusion(12,e,2)
        decay(12,e,2)
    decay(11,0,2)
    decay(14,0,3)
    for typ in 'DJ':
        A=gam(15,0,typ)
        B=lin(15,0,0,typ,2)
        print(typ,'transfer at 15',A.tolist(),'cap 17',B.tolist())
        assert A.det()!=0 and rank(B)==1
    print('all fusion checks passed')
