"""Highest-weight one arbitrary row in the right-multiplication two-colour basis.
Coordinates are its u=0 output component; translation recovers all other powers.
Remaining global angular equations are fixed in number at L=n-e.
"""
from pole import *
def invh(n,h):
    return 2*n+1-h
@cache
def cone(n,e,u):
    P=4*n-2
    s=2*n-e-1+u
    J=tuple((H,s-shiftc(H)) for H in combinations(range(2*n+2),3) if 0<=s-shiftc(H)<=P)
    return J,{t:i for i,t in enumerate(J)}
def ladder(n,e,u,q):
    cols,ix=cone(n,e,u)
    prev,_=cone(n,e,u-1)
    A=np.zeros((len(prev),7),np.int64)
    V=A.copy()
    for i,(H,j) in enumerate(prev):
        if j<4*n-2:
            A[i,0]=ix[H,j+1]
            V[i,0]=j+1
        for a,h in enumerate(H):
            z,b=divmod(h,2)
            cases=[(h+2,z+1)] if z<n else []
            if b:cases+=[(h-1,-1)]
            for p,(t,c) in enumerate(cases):
                if t in H:continue
                K=H[:a]+(t,)+H[a+1:]
                A[i,2*a+1+p]=ix[tuple(sorted(K)),j]
                V[i,2*a+1+p]=c*sg(K)
    V=V*pow(u,-1,q)%q
    return A,V
def symm(n,e,Hj,q):
    # At highest power u=F+1 and for R, transfer to u=0 by a finite translation.
    H0,Q0=zip(*cone(n,e,0)[0])
    H1,Q1=zip(*Hj)
    X=np.array(H1,np.int64)
    Y=np.array(H0,np.int64)
    # Translated U_i -> sum_a choose(i,a)(U_a - V_a); V_i -> sum choose(i,a)V_a.
    M=np.zeros((2*n+2,2*n+2),np.int64)
    for i in range(n+1):
        for j in range(i+1):
            c=comb(i,j)%q
            M[2*i,2*j]=M[2*i+1,2*j+1]=c
            M[2*i,2*j+1]=-c
    B=binomtrans(4*n-2,4*n-2,q)
    W=B[np.array(Q1)[:,None],np.array(Q0)]
    T=np.empty((len(X),len(Y)),np.int64)
    for i in range(0,len(X),48):
        U=M[X[i:i+48,None,:,None],Y[None,:,None,:]]
        a,b,c=U[:,:,0,:].transpose(2,0,1)
        d,f,g=U[:,:,1,:].transpose(2,0,1)
        h,j,k=U[:,:,2,:].transpose(2,0,1)
        T[i:i+48]=((a*(f*k-g*j)+b*(g*h-d*k)+c*(d*j-f*h))%q)*W[i:i+48]%q
    return T
def globalrows(n,e,q):
    return symm(n,e,cone(n,e,5*n-2)[0],q)
def rawR(n,e,q):
    V0=V(e,11-e)[0]
    R=invariant(e,n,11-e)
    res=defaultdict(int)
    for i,t in R.items():
        u,H=V0[i];j=wt(e,u,H)
        X=[]
        for h in H:
            d,b=decode(h);F=5*n-3
            if b:X.append([(2*d,-d-1),(2*d+3,F+1-d)])
            else:X.append([(2*d,1),(2*d+3,1)])
        for items in product(*X):
            c=prod(a for _,a in items)
            if not c:continue
            K=tuple(invh(n,h) for h,y in items)
            if len(set(K))!=3:continue
            res[tuple(sorted(K)),4*n-2-j]+=sg(K)*t*c
    return {y:x%q for y,x in res.items() if x%q}
def readrow(n,e,q):
    T=rawR(n,e,q)
    M=symm(n,e,list(T),q)
    return (np.array([*T.values()],np.int64)[None,:]@M)%q
class Slab:
    def __init__(self,n,e,q,kmax=5):
        self.n=n;self.e=e;self.q=q
        self.F=5*n-3
        self.P=4*n-2
        self.size=len(cone(n,e,0)[0])
        self.G=globalrows(n,e,q)
        self.R=readrow(n,e,q)
        self.E={}
        self.req={}
        for u in range(1,max(powers_used(kmax))+1):
            self.E[u]=ladder(n,e,u,q)
        for k in range(3,kmax+1):
            req=[];blocks={}
            for u in powers_used(k):
                i=len(req)
                req.extend([(*H,u,j) for H,j in cone(n,e,u)[0]])
                blocks[u]=slice(i,len(req))
            self.req[k]=(np.array(req,np.int64),blocks)
    def rows(self,k,ha,count,rng,AB=None):
        q=self.q;n=self.n
        Z,C,H=measurements(2*n,n,k,ha,count,q,rng,'colour',AB=AB)
        C=np.ascontiguousarray(C.reshape(count,2,n+1,k+2).transpose(0,2,1,3).reshape(count,2*n+2,k+2))
        req,blocks=self.req[k]
        T=combine((Z,C,H),req,q)
        Y=None
        for u in range(max(blocks),-1,-1):
            if u in blocks:
                if Y is None:Y=T[:,blocks[u]]
                else:Y+=T[:,blocks[u]]
            if u:
                A,V=self.E[u]
                Y=Y%q
                D=np.zeros((count,len(A)),np.int64)
                for i in range(7):
                    D+=Y[:,A[:,i]]*V[None,:,i]
                Y=D
        return Y%q
def abwindow(n,ha,r,s,count,q,rng):
    # r coherent, s ordinary low.
    d=n+1-ha
    A=np.zeros((count,d+1),np.int64)
    b=s+1-ha
    if b>=0:A[:,:b+1]+=rng.integers(0,q,size=(count,b+1),dtype=np.int64)
    a=r+1-ha
    if a>=0:
        X=rng.integers(0,q,size=(count,a+1),dtype=np.int64)
        row=np.array([comb(n-r,i)%q for i in range(n-r+1)],np.int64)
        for i in range(a+1):A[:,i:i+len(row)]+=X[:,i,None]*row
    return A%q
def pilot(n,e=6,kmax=4,op=1,q=251,seed=374):
    t=monotonic();A=Slab(n,e,q,kmax);rng=np.random.default_rng(seed)
    print('high',n,e,'raw',A.size,'Nglob',len(A.G),'t',round(monotonic()-t,2),flush=True)
    S=Stream(A.size,q)
    S.add(A.G)
    print('   rank global',S.rank,'allowed',S.N-S.rank,'read',S.adds(A.R),flush=True)
    if op==0:seq=[(n,-1)]
    if op==1:seq=[(3,-1),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(n,-1)]
    if op==2:seq=[(3,-1),(4,-1),(5,-1),(6,-1),(7,-1),(8,-1),(10,-1),(n,-1)]
    if op==3:seq=[(3,3),(3,4),(3,5),(3,6),(3,8),(3,10),(n,-1)]
    if op==4:seq=[(3,-1),(3,0),(3,1),(3,2),(3,3),(4,3),(4,4),(5,4),(5,5),(n,-1)]
    for r,s in seq:
        for k in range(3,kmax+1):
            ha0=list(haall(2*n,k))
            ha0.sort(key=lambda a:abs(k+2-2*a))
            count=24
            while ha0:
                nxt=[]
                for ha in ha0:
                    if max(ha,k+2-ha)>max(r,s)+1:continue
                    T=tuple(abwindow(n,h,r,s,count,q,rng) for h in (ha,k+2-ha))
                    X=A.rows(k,ha,count,rng,T)
                    if S.add(X)>=3:nxt.append(ha)
                ha0=nxt
            print(' r s',r,s,'k',k,'rank',S.rank,'ker',S.N-S.rank,'R',S.adds(A.R),'t',round(monotonic()-t,2),flush=True)
            if not S.adds(A.R)[0]:return S,A
        if r+s>=n+min(kmax+2,6)-2 or r==n:break
    return S,A
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    if args:pilot(*args)
    else:
        for n in [9,11,12,13]:pilot(n,6,4,0)
