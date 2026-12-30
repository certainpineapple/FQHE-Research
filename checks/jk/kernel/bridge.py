"""Conditional checks for (8). No ten-particle functional is imposed."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
from selector import *
def check_bridge():
    rs.points=grids
    S=leaf(5,2,2,True)
    assert S.dim==16
    assert test(5,2,8,True,4,-1,hw=True)
    # Each unnamed input below is either a true small leaf, in (8),
    # or in the single-center comparison of the extension argument pp. 5.2.
    def row(name,k,j,d,a,b,x,y,n=12,X=(),Y=()):
        need=set()
        for w in X+Y:need.add((w.k,w.j,w.e))
        def fetch(i,h,e,g):
            for w in X+Y:
                if (i,h,e)==(w.k,w.j,w.e):
                    need.discard((i,h,e))
                    return w
            assert i+3*h<=9 or (h==1 and ((i==7 and e<=2) or (i==8 and e==2))) or (h==2 and i in (5,6) and e<=1),(i,h,e)
            return leaf(i,h,e,g)
        W=Parent(k,j,d-deg(k),True,a,b,x,y,fetch,n,0,name)
        assert not need
        if name.startswith('exclude'):assert not W.dim
        return W
    # Only the paths that changed with the substitution S -> E2 D11[2].
    H=row('H',6,2,13,7,1,3,2,X=(S,))
    row('exclude18',7,2,18,6,-1,1,0)
    A=row('I7',7,2,19,7,0,2,1,X=(H,))
    assert A.dim==1
    row('exclude19',7,2,19,7,-1,2,1,X=(H,))
    row('exclude26',8,2,26,7,-2,1,0,X=(A,))
    row('exclude27',8,2,27,8,-1,1,1,X=(A,))
    row('exclude13',6,2,13,5,-1,1,0,17,X=(S,))
    J=row('J',7,1,21,8,0,3,0)
    B=row('B',8,1,29,9,-1,2,0,X=(J,))
    T=row('T',6,2,13,7,0,3,1,22,X=(S,))
    U=row('U',7,2,20,7,0,1,2,X=(T,),Y=(J,))
    row('exclude28',8,2,28,8,-1,1,1,X=(U,),Y=(B,))
    G=row('G',6,2,14,6,0,1,2,40,X=(S,))
    row('exclude20',7,2,20,6,-1,1,0,X=(G,))
    M=row('L',7,1,21,7,0,2,0)
    V=row('V',7,2,21,7,0,1,1,37,X=(G,),Y=(M,))
    row('exclude29',8,2,29,8,-1,1,0,24,X=(V,))
    say('bridge from (8) OK')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    check_bridge()
