"""Integer tests for the six remaining free-electron image, both families together.
All columns left-normalized. Run with python -B joint_decay.py."""
from mix import *
def delete(k,d,moves):
    if not moves:
        assert d==0 and k in (1,3)
        return joint(k,-base(k),int(k==3))
    q,v=moves[0]
    return tr(delete(k-q,d-v,moves[1:]),k,d-base(k),d-v-base(k-q),q)
def checked(i,j,d,g=-1,a=None,extra=(),other=False):
    k=i+3*j
    e=d-base(i)
    C=joint(k,e,j)
    assert C.nrows()==rank(C)==C.rank()
    B=fmpz_mat(cutrows(k,e,j,a,g,None,True))
    start=B.rank()
    t=base(k)+e
    for powers in extra:
        y=t-2-sum(powers)
        row=delete(k,t,[(3,y)]+[(1,v) for v in sorted(powers,reverse=True)]+[(3,2)])
        B=stack(B,row)
    mid=B.rank()
    if other:
        assert (i,j,d)==(3,2,0)
        B=stack(B,delete(9,36,[(3,23),(1,7),(1,3),(1,3)]))
    print((i,j,d),'alpha gamma',a,g,'ranks',start,mid,B.rank(),'image',C.nrows(),flush=True)
    assert B.rank()==rank(B)==C.nrows()
if __name__=='__main__':
    assert __debug__
    for i,j,d in [(2,3,-2),(3,2,-1),(3,3,-1),(3,3,0),
                  (4,2,2),(4,3,2),(5,2,6),(5,2,7),(6,2,11),(6,2,12)]:
        checked(i,j,d)
    checked(2,2,-2,-1,-1,[(5,)])
    checked(2,2,-2,-2,None,[(6,)])
    checked(3,2,0,-1,2,[(4,7),(4,8),(5,6),(5,7),(5,8),(6,6)],True)
    checked(4,2,3,-1,None,[(4,5,9),(4,5,10),(4,6,8)])
    print('all decay and contact tests passed')
    # Seven free variables and two centers at d=18, third triple prohibited.
    C=joint(13,0,2)
    F=joint(13,0,3)
    assert C.ncols()==C.rank()==F.rank()==rank(F)==6
    print('13, degree 86, second and third fusion',C.rank(),F.rank())
    # Necessary degree bounds for a nonzero maximal fusion, with m=3,4,5.
    # Beyond j=12 the last value is a subsolution at every subsequent step.
    q={6:[12]*13,7:[19,19,19],8:[28,28],9:[38,37],10:[50]}
    for k in range(7,16):
        A=q.setdefault(k,[])
        while len(A)<13:
            j=len(A)
            x=k*q[k-1][j]+(j*A[-1] if j else 0)
            A.append(-(-x//(k+j-2)))
        assert A[-1]==A[-2] and k+13-2>(k-2)*A[-1]-k*q[k-1][-1]
        if k in (9,12,15):
            m=k//3
            assert min(A)=={9:33,12:63,15:105}[k]
            margins=[2*(a-6*m*(m-1))+3*(m+j) for j,a in enumerate(A)]
            assert min(margins)>0
            print('k',k,'lower bound',min(A),'twice minimum lower-flux excess',min(margins))
    print('maximal-fusion checks passed')
