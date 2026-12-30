"""Actual ten-variable extensions, projected after the subgroup checks."""
from res_space import *
class Registry:
    def __init__(self,mx=9):
        self.mx=mx
        self.data={}
        self.need={}
        self.start={}
        self.act={}
    def get(self,k,j,e,g):
        if k+3*j<=self.mx:
            if e<0:return empty
            self.need[k+3*j]=max(e,self.need.get(k+3*j,-1))
            return leaf(k,j,e,g)
        if e<self.start[k,j,g]:return empty
        if e<=self.act.get((k,j,False),-100):return leaf(k,j,e,g)
        return self.data[k,j,e,g]
    def group(self,k,j,g,a,b,start,widths,num=50):
        self.start[k,j,g]=start
        self.act[k,j,g]=start-1
        assert k*(a+start-1)+j*(b+start-1)<2*(deg(k)+start-1)
        for e,(wx,wy) in enumerate(widths,start):
            p=Parent(k,j,e,g,a+e,b+e,wx,wy,self.get,num)
            if p.dim==hinv(k,j,e,g) and self.act[k,j,g]+1==e:
                self.act[k,j,g]=e
                p=leaf(k,j,e,g) if p.dim else empty
            self.data[k,j,e,g]=p

@cache
def p1M(l,e):
    R=inputs(l,e+1)
    idx={T:i for i,T in enumerate(R)}
    B=ZERO(len(R),len(inputs(l,e)))
    for i,T in enumerate(inputs(l,e)):
        for S,z in pmul(T,1).items():B[idx[S],i]=z
    return B*inv(l)%P
@cache
def fusedrow(k,e,j):
    with redirect_stdout(StringIO()):
        return arr(nmod_mat(fmpz_mat(fp(k,e,j)),P))

def projectionbasis(M):
    if not M.size:return M[:,:0]
    R,d=nmod_mat((M%P).tolist(),P).rref()
    p=[next(i for i,x in enumerate(v) if x) for v in R.tolist()[:d]]
    return M[:,p]
def inbasis(X,Y):
    # full column rank interpolation for X*U=Y
    A=np.hstack([X,Y])
    M,d=nmod_mat((A%P).tolist(),P).rref()
    assert d==X.shape[1]
    U=arr(M)[:d,d:]
    assert not np.any((X@U-Y)%P)
    return U
@cache
def top9():
    p=Parent(10,0,2,False,13,0,6,0,leaf,num=18)
    assert p.dim==29
    return p
def sample9(i):
    r=109+397*i
    Z=[]
    for j in range(9):
        r=r*16807%2147483647
        Z.append(r%P)
    return tuple(Z)
@cache
def covector():
    Z=np.array([fastrow(9,5,sample9(i)) for i in range(40)])
    F=arr(nmod_mat(operator(10,2,8),P))
    L=Z@F%P
    assert projectionbasis(L).shape[1]==39
    assert projectionbasis(L[:39,:]).shape[1]==39
    # Use the first 39 independent columns in lexicographic label order.
    _,d=nmod_mat(L.tolist(),P).rref()
    R=nmod_mat(L.tolist(),P).rref()[0].tolist()
    piv=[next(i for i,x in enumerate(v) if x) for v in R[:d]]
    assert d==39 and len(inputs(10,2))==42
    assert np.array_equal(Z[0],np.array(row(9,5,roots2coeff(sample9(0)))))
    say('selector omits zero-based columns',sorted(set(range(42))-set(piv)))
    assert piv==list(range(39))
    @cache
    def matching(x,t):
        if t==0:return 1
        if len(x)<2*t:return 0
        v=matching(x[1:],t)
        for i,y in enumerate(x[1:],1):
            v+=pow(x[0]-y,12,P)*matching(x[1:i]+x[i+1:],t-1)
        return v%P
    T=[]
    for i in range(40):
        x=sample9(i)
        T.append(comb(12,8)*sum(pow(u,4,P)*matching(x[:a]+x[a+1:],3)
                                for a,u in enumerate(x))%P)
    J=ker(L.T).T
    assert J[0,39]==1 and int((J@np.array(T)%P)[0])==8328
    say('physical M=93 matching polynomial, normalized lambda mod P: 8328')
    C=J@Z%P
    return C
class Mixed(Parent):
    # Project untruncated ten-person extension through H=[x^8]P.
    def __init__(self,j=2,g=False,a=5,b=2,one=False):
        p=top9()
        k=10-3*j
        pieces=[]
        maps=[]
        i=0
        super().__init__(k,j,2,False,13-4*j,2,6,0,leaf,num=0,goal=0,progress=False)
        self.g=g
        C=p.C
        constraints=[]
        for q,r,w,kids in p.blocks:
            for h,H in kids:
                M=H.maps[0]@C[i:i+H.dim,:]%P
                i+=H.dim
                e=5-h
                W=fusedrow(9,e,j)
                L=leaf(9-3*j,j,e,False)
                B=W@M%P
                if L.dim:
                    pieces.append(inbasis(W@L.maps[0]%P,B))
                else:assert not B.any()
                if g and e>=1:constraints.append(fusedrow(9,e,j+1)@M%P)
                if h+8>a+4*j:constraints.append(B)
                for u in range(e,5):M=p1M(9,u)@M%P
                maps.append(M)
        M=sum(maps)%P
        if one:constraints.append(covector()@M%P)
        if b<2:
            # a cap on a center of H=[x^8]P.
            with redirect_stdout(StringIO()):V=cap(9,5,j,3,b+28)
            if V:constraints.append(arr(nmod_mat(fmpz_mat(V),P))@M%P)
        B=np.vstack(pieces)
        assert B.shape[0]==self.width
        if constraints:B=B@ker(np.vstack(constraints))%P
        self.C=projectionbasis(B)
        self.dim=self.C.shape[1]
        hidden=hinv(10,0,2,False)-hinv(4,2,2,False)
        say('mixed j,gate,a,b,one; before/after',j,g,a,b,one,B.shape[1],self.dim)
        assert B.shape[1]-self.dim==hidden==4
