"""Twelve-variable projection, one row, and a pencil for all shell sizes."""
from res_mixed import *
class Full(Registry):
    def __init__(self):
        super().__init__(9)
        self.D={}
    def full(self,l,e,ax,wx,goal,n,replace=True):
        K=Parent(l,0,e,False,ax,0,wx,0,self.get,n,goal)
        if replace:
            if K.dim==hinv(l,0,e,False):
                self.D[l,e]=leaf(l,0,e,False) if K.dim else empty
            else:self.D[l,e]=K
        return K
    def get(self,k,j,e,g):
        assert not j and not g
        if k==9:return super().get(k,j,e,g)
        if e<0:return empty
        return self.D[k,e]

def op(l,e,b):
    return arr(nmod_mat(operator(l,e,b),P))
@cache
def powerMean(l,e,a):
    if not a:return np.eye(len(inputs(l,e)),dtype='int64')
    return p1M(l,e+a-1)@powerMean(l,e,a-1)%P
@cache
def read(F,B):
    # Coordinate powers of successive free electrons,
    # output in ordinary D9 label coordinates.
    l=F.l;t=F.t;d=t-sum(B)-deg(9)
    assert l-len(B)==9 and min(B,default=1)>=0
    Q=ZERO(len(inputs(9,d)),F.dim)
    if d<0:return Q
    if isinstance(F,Leaf):
        M=F.maps[0]
        for a in B:
            M=op(l,t-deg(l),a)@M%P
            l-=1;t-=a
        return M
    a=B[0]
    assert len(F.blocks)==1
    q,m,w,K=F.blocks[0]
    h=a-m
    assert h>=0,(l,t,a,m,B)
    i=0
    for b,H in K:
        C=F.C[i:i+H.dim,:]
        i+=H.dim
        if b<h:continue
        scale=(-1)**h*fall(b,h)*inv(prod(range(m+1,m+h+1)))%P
        r=b-h
        for J in product(range(r+1),repeat=len(B)-1):
            k=r-sum(J)
            if k<0:continue
            V=tuple(x-y for x,y in zip(B[1:],J))
            if min(V,default=1)<0 or d<k:continue
            c=factorial(r)//(prod(factorial(u) for u in J)*factorial(k))
            c=c*pow(9,k,P)*pow(H.l,-r,P)*scale%P
            M=powerMean(9,d-k,k)@read(H,V)%P
            Q=(Q+c*(M@C%P))%P
    return Q
def triple(F,i):
    Q=ZERO(len(inputs(9,F.t-i-deg(9))),F.dim)
    for a in range((i+2)//3,15):
        for b in range((i-a+1)//2,min(a,26-a)+1):
            c=i-a-b
            w=1 if a==c else 3 if a==b or b==c else 6
            Q+=w*read(F,(a,b,c))
    return Q%P
def ward(F):
    A,B,C=[triple(F,i) for i in (37,36,35)]
    D=[fusedrow(9,e,0) for e in range(3)]
    U=D[0]@A%P
    V=D[2]@((C+36*p1M(9,1)@B)%P)%P
    W=D[2]@(raiseJK(9,1,8)@B%P)%P
    say('f12 width/after bound',F.dim,ker(U).shape[1],'all triple invisible',ker(np.vstack([U,D[1]@B%P,V])).shape[1])
    # The highest-weight JK polynomial at D=8 is killed by the raising operator.
    # Hence rank at most eight on the ordinary nine-dimensional D9[1].
    assert ker(np.vstack([U,D[1]@B%P,V])).shape[1]==0
    R=D[2]@raiseJK(9,1,8)%P
    assert projectionbasis(R).shape[1]==8
    J=ker(R.T).T@V%P
    K=ker(np.vstack([U,J]))
    assert K.shape==(10,7)
    # Imposing J is valid over Q for n != 3, prior to modular reduction.
    X=V@K%P;Y=W@K%P
    from flint import nmod_poly
    Z=nmod_mat([[pow(i,b,P) for b in range(6)] for i in range(6)],P).inv()
    polys=[]
    for I in [(0,1,2,3,4),(2,3,4,5,6)]:
        vals=[]
        for s in range(6):
            L=(s*X-Y)[9:14,:][:,I]%P
            vals.append([int(nmod_mat(L.tolist(),P).det())])
        A=Z*nmod_mat(vals,P)
        polys.append(nmod_poly([int(v[0]) for v in A.tolist()],P))
    assert polys[0].gcd(polys[1]).degree()==0
    say('Ward five-minors in n-3',*polys,'gcd',polys[0].gcd(polys[1]))
    say('all n>=4, singlet image upper 2')

def shell():
    r=Full()
    for e,n0 in [(-2,3),(-1,3),(0,5),(1,5)]:
        h=r.full(10,e,11+e,e+3,hinv(10,0,e,False),n0)
        assert h.dim==hinv(10,0,e,False)
    r.D[10,2]=top9()
    r.full(10,3,14,6,51,14)
    assert r.full(11,-1,11,1,0,3,False).dim==0
    for e in [0,1,2]:
        K=r.full(11,e,12+e,4,hinv(11,0,e,False),10)
        assert K.dim==[3,10,33][e]
    assert r.full(12,-1,12,1,0,3,False).dim==0
    assert r.full(12,0,13,2,1,5,False).dim==1
    F=r.full(12,1,14,3,8,6)
    assert F.dim==10
    assert r.need[9]<=5
    # Explicit one-row selector. The same functional acts at all spectator powers.
    g=covector()
    for M in (r.D[10,2],r.D[11,1],F):
        terms={10:[(8,)],11:[(11,8)],12:[(12,12,8),(13,11,8),(14,10,8)]}[M.l]
        V=[g@read(M,S)%P for S in terms]
        d=ker(np.vstack(V)).shape[1]
        say('lambda at',M.l,'coordinates',M.dim,'left',d)
        assert d=={10:28,11:9,12:8}[M.l]
        if M.l==12:assert ker(np.vstack(V[:2])).shape[1]==8
    ward(F)
    return F
