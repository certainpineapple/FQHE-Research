"""Check the rotation term of the nine-body kernel (4)-(5) against direct determinant
differentiation at the SAME grids. Reuse original electron rows and HW basis.
Take the four 7x7 minors as polynomials by permutation expansion, no interpolation in s."""
from math import prod,factorial
import numpy as np
from flint import nmod_poly,nmod_mat
from centerlink import grids,leaf,Parent,empty,ylink,concat,ker,inputs
from local_audit import cols,labels,weights,P

def integral_tangent(u,v,W):
    z=tuple(u)+tuple(v)*3
    a=[int(x) for x in z]
    yy=[[int(c)%P for c in cols(12,72,tuple((x+r*x*x)%P for x in a))] for r in range(73)]
    b=np.array(yy,dtype='int64')@W%P
    coeff=np.array([x*pow(factorial(72),-1,P)%P for x in weights(72,1)],dtype='int64')
    R=(coeff@b-(12*sum(u)+36*sum(v))*b[0])%P
    return b[0],R
def ycheck(z,X,W):
    x=z[:6];y=z[6:]
    B=np.zeros((5,8),dtype='int64')
    C=B.copy()
    for b in y:
        t=[i for i in y if i!=b]
        u=tuple(pow(i-b,-1,P) for i in x)
        v=tuple(pow(i-b,-1,P) for i in t)
        L=prod(pow(i-b,16,P) for i in x)*prod(pow(i-b,46,P) for i in t)%P
        a,r=integral_tangent(u,v,W)
        for h in range(5):
            B[h]+=(((-2*sum(v)*b**h-(h*b**(h-1) if h else 0))*L)%P)*a
            C[h]+=((L*b**h)%P)*r
    B%=P;C%=P
    b,c=ylink(z,X)
    assert (b==B).all() and (c==C).all()
    return B,C
def det_poly(A,C):
    R={0:nmod_poly([1],P)}
    for i in range(7):
        T={}
        for m,a in R.items():
            for j in range(7):
                if m>>j&1:continue
                new=m|(1<<j)
                b=nmod_poly([int(C[i,j]),int(A[i,j]-C[i,j])],P)
                T[new]=T.get(new,nmod_poly([],P))+a*b*((-1)**((m>>(j+1)).bit_count()))
        R=T
    return R[127]
def check():
    X=leaf(6,2,1,False)
    old=dict(zip(inputs(12,1),X.maps[0].tolist()))
    assert set(old)==set(labels(12,72))
    W=np.array([old[t] for t in labels(12,72)],dtype='int64')
    assert W.shape==(9,8)
    Y=[grids(6,3,i) for i in range(7)]
    F=Parent(6,3,1,False,6,0,2,2,lambda k,j,e,g: empty if k==6 else leaf(k,j,e,g),0,0,progress=False)
    A=concat([F.at(z,5) for z in Y])
    B,C=map(concat,zip(*[ycheck(z,X,W) for z in Y]))
    print("all direct degree-72 directional derivatives and y rows agree; 7 grids x 3 centers, 5 moments, 8 columns")
    assert A.shape==(35,12) and nmod_mat(A.tolist(),P).rank()==12
    K=ker(A.T).T
    A=K@B%P; C=K@C%P
    assert K.shape==(23,35)
    g=None
    for row,col,d in [(0,0,7),(0,1,5),(0,2,3),(1,0,0)]:
        I=[j for j in range(8) if j!=col]
        f=det_poly(A[row:row+7,:][:,I],C[row:row+7,:][:,I])
        g=f if g is None else f.gcd(g)
        print("direct polynomial minor",row,col,f,"gcd degree",g.degree())
        assert g.degree()==d
if __name__=='__main__':check()
