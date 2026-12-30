"""E2 projection of full unmerged inputs. A separate system for E3."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
from fifteen import *
from selector import grids,rs
class Project(Parent):
    def __init__(self,F,L):
        l=F.k
        self.src=F
        k=l-6;j=2;e=F.t-deg(l)
        m=max({10:8,11:11,12:12}[l],F.m)
        w=F.t-deg(l-1)-m+1
        if not (w>=1):raise ValueError((l,F.t,w))
        def child(i,j,e,g):return two(L[l-1,deg(l-1)+e])
        super().__init__(k,2,e,False,F.t-deg(l-1)-8,e,w,0,child,0,0,progress=False)
        Q=pathRead(F,(m,))
        self.C=np.vstack([Q[F.t-m-h] for h,N in self.blocks[0][-1]])
        assert self.C.shape==(self.width,F.dim)
        self.dim=F.dim
        self.g=False
class RawLeaf(Leaf):
    def __init__(self,F):
        self.dim=F.dim
        self.k=F.k-6;self.l=F.k;self.j=2;self.t=F.t;self.e=F.t-deg(F.k)
        self.maps=[leaf(F.k,0,self.e,False).maps[0]]
        self.ex=self.ey=0
@cache
def two(F):
    if F.k==9:return RawLeaf(F)
    return Project(F,srcL)
def init(L):
    global srcL
    srcL=L
    rs.points=grids
    for F in (L[12,72],L[11,59],L[11,60],L[12,71]):
        H=two(F)
        say('project',F.k,F.t,H.dim,H.width,H.c,H.case)
def endjet(U,V,base):
    # R_{12,36}
    a,b=base.value(U+V,2)
    return a,(b+( (base.ex-12)*sum(U)+(base.ey-36)*sum(V))*a)%P
def ylink(Z,base):
    # inputs are k=6, j=3.  Exponents 16,46. w=2 both. t=120. c=5
    k=6;X=Z[:k];Y=Z[k:]
    M=ZERO(5,base.dim)
    R=ZERO(5,base.dim)
    for b in Y:
        W=tuple(u for u in Y if u!=b)
        F=prod(pow(x-b,16,P) for x in X)*prod(pow(y-b,46,P) for y in W)%P
        U=tuple(inv(x-b) for x in X)
        V=tuple(inv(y-b) for y in W)
        A,B=endjet(U,V,base)
        for i in range(5):
            c=pow(b,i,P)
            d=i*pow(b,i-1,P)%P if i else 0
            M[i]+=F*((-2*sum(V)*c%P-d)%P)%P*A
            R[i]+=F*c%P*B
    return M%P,R%P
def nodes(L):
    cacheU={}
    def grab(k,j,e,g):
        l=k+3*j
        if l<=9 or (l in (10,11,12) and e<=0) or (l==10 and e<=1):
            return leaf(k,j,e,False)
        if j==2 and k==4 and e==2:return Q
        if j==2:return two(L[l,deg(l)+e])
        return cacheU[k,e]
    # Use a projected ten-person certificate for the two-center child.
    Q=Mixed(2,False)
    for k,e,x,y,n in [(2,1,2,3,16),(3,1,2,3,17),(4,0,2,2,14),(4,1,2,3,17),
                       (2,2,2,3,26),(3,2,3,3,30),(4,2,3,3,40),(5,0,2,2,10),(5,1,2,3,17),(5,2,3,3,38)]:
        a=deg(k)-deg(k-1)+e
        N=Parent(k,3,e,False,a,e,x,y,grab,n)
        hid=2 if k==5 and e>=1 else int((k,e)==(4,2))
        assert N.dim==hinv(k,3,e,False)+hid
        cacheU[k,e]=N if (k,e)==(4,2) else leaf(k,3,e,False)
        say('clock',round(perf_counter()-clock,2))


    def grab2(k,j,e,g):
        if j==1:return leaf(k,j,e,False)
        return two(L[11,58+e])
    K0=Parent(6,3,0,False,5,0,2,2,grab,8)
    H=Parent(6,2,2,False,7,2,3,3,grab2,18)
    H0=Parent(6,3,1,False,6,1,2,3,lambda k,j,e,g: H if k==6 and j==2 and e==2 else grab(k,j,e,g),20)
    assert K0.dim==1 and H.dim==24 and H0.dim==10 and hinv(6,3,1,0)==8
    assert hinv(11,0,2,0)==29 and hinv(5,2,2,0)==27
    say('rational hidden HW kernel in E2 D11[2] = 29-27=2')
    return cacheU

def ward15():
    # The E3 upper certificate already shows that E2 g12 is in E2 D12[1].
    # Keep n-4 symbolically. Eliminate twelve possible x data of E3 g15.
    from flint import nmod_poly
    X=leaf(6,2,1,False)
    F=Parent(6,3,1,False,6,0,2,2,lambda k,j,e,g: empty if k==6 else leaf(k,j,e,g),0,0,progress=False)
    Y=[grids(6,3,i) for i in range(7)]
    A=concat([F.at(Z,5) for Z in Y])
    B,C=map(concat,zip(*[ylink(Z,X) for Z in Y]))
    K=ker(A.T).T
    assert rkM(A)==A.shape[1]==12
    Z1=K@B%P;Z2=K@C%P
    say('Ward sizes', A.shape,Z1.shape,'ranks at n-4=0,1',rkM(Z2),rkM(Z1))
    W=nmod_mat([[pow(i,b,P) for b in range(8)] for i in range(8)],P).inv()
    gcd=None
    for off in range(0,Z1.shape[0]-6):
        for drop in range(8):
            I=[i for i in range(8) if i!=drop]
            vals=[]
            for s in range(8):
                M=(s*Z1+(1-s)*Z2)[off:off+7,:][:,I]%P
                vals.append([int(nmod_mat(M.tolist(),P).det())])
            R=W*nmod_mat(vals,P)
            f=nmod_poly([int(x[0]) for x in R.tolist()],P)
            if f.degree()<0:continue
            g=f if gcd is None else gcd.gcd(f)
            if gcd is None or g.degree()<gcd.degree():
                say('n-4 minor: start,omit',off,drop,f,'gcd',g)
            gcd=g
            if g.degree()==0:return True
    say('end gcd',gcd)
    return False
