from centerlink import *
from overlap import inspector
class Gate(Node):
    def __init__(self,F,C):
        for x in ('k','j','l','e','t','ex','ey'):setattr(self,x,getattr(F,x))
        self.F=F;self.C=C
        self.dim=C.shape[1]
        self.g=True
    def jets(self,Z,r):
        return self.F.value(Z,r)@self.C%P
def lead3(L,gate):
    F=two(L[12,72])
    B=Gate(F,ker(gate(12,72,3)))
    say('6,2,12 upper',B.dim)
    J={(6,2,1):B}
    def fetch(k,j,e,g):
        if (k,j,e) in J:return J[k,j,e]
        if k+3*j<=9 or (k+3*j==10 and e<=1) or (k+3*j in (10,11,12) and e<=0) or (j==3 and k<=6 and e<=1):
            return leaf(k,j,e,g)
        raise KeyError((k,j,e,g))
    for k,j,e,ax,ay,wx,wy,n in [(7,2,0,6,-1,1,0,4),(7,3,0,6,0,1,1,8)]:
        assert B.dim==4
        H=Parent(k,j,e,True,ax,ay,wx,wy,fetch,n)
        J[k,j,e]=H
    assert J[7,2,0].dim==1 and J[7,3,0].dim==0


def no_double():
    # x=(0,1), Y=a, Z=1+b. At d=-2, E2 D8[0] is two-dimensional.
    # An absent double pole forces [a^2] at all b to vanish.
    N=leaf(2,2,0,False)
    B=arr(nmod_mat([[pow(a,b,P) for b in range(24)] for a in range(24)],P).inv())
    S=np.stack([B[2]@np.stack([fastrow(8,0,(0,1,a,a,a,y+1,y+1,y+1)) for a in range(24)])%P@N.maps[0]%P for y in range(24)])
    M=B[2:4]@S%P
    assert M.shape==(2,2) and rkM(M)==2
    say('D8 minimum two pairs [a^2 b^(2,3)]',M.tolist())
    assert hinv(6,3,0,True)==0 and hinv(6,3,1,True)==2
    assert hinv(6,2,1,True)==2 and hinv(7,2,0,True)==0
    assert hinv(5,2,2,True)==16
