"""Random characteristic-p probing of the frozen 2r/one-exciton contact space.
The free row is an arbitrary map at fixed shift. The other 2r-1 rows use
m'=r-1, P'=P-(n-r)/2, which need not agree with the Jastrow degree inside.
"""
from fast import *
from freeze import testF,contactsF,readleaf
@cache
def translate(M,q):
    P=2*M-2
    z=np.array([[comb(i,j)*(-1)**(i-j) if j<=i else 0 for j in range(P+1)] for i in range(P+1)],dtype=np.int64)%q
    C=np.zeros((M+2,M+2),np.int64)
    for i in range(M+1):
        for j in range(i%2,i+1,2):C[j,i]=comb(i//2,j//2)*(-1)**((i-j)//2)
    r=M//2
    # top row is given coefficient -P' later.
    U=np.zeros_like(C)
    C[M+1,M+1]=1
    for j in range(r+1):
        C[2*j,M+1]=comb(r+1,j)*(-1)**(r+1-j)
        if j<r:U[2*j+1,M+1]=-comb(r,j)*(-1)**(r-j)
    return z,C%q,U%q
@cache
def qreq(M,e):
    req=[];sign=[];weights=[]
    for u,R,j in inputsF(M,e)[0]:
        H=tuple(x for x in range(M+2) if x not in R)
        sign.append(sg(H+R))
        req.append([*H,u,j])
    return np.array(req,np.int64),np.array(sign,np.int64)
def sampleF(M,n,e,k,ha,count,q,rng,r0=False):
    Z,C,H=measurements(M,n,k,ha,count,q,rng,kind='monomial')
    P=2*M-2
    req,sign=qreq(M,e)
    if r0:
        # Only requests with u<=13 can contribute.
        ans=np.zeros((count,len(req)),np.int64)
        z=req[:,3]<=13
        ans[:,z]=combine((Z,C,H),req[z],q)
        return ans*sign[None,:]%q
    B,D,U=translate(M,q)
    p=PP2(M,n)*pow(2,-1,q)%q
    C=((D+U*p)%q@C)%q
    # Multiply t -> t-1 in the free polynomial. Multiply f -> f(x+1).
    Z=np.ascontiguousarray(Z.transpose(0,1,3,2))
    Z=((Z@B)%q).transpose(0,1,3,2)
    ans=np.zeros((count,len(req)),np.int64)
    for start in range(0,int(req[:,3].max())+1,14):
        z=(req[:,3]>=start)&(req[:,3]<start+14)
        if not z.any():continue
        vr=req[z].copy();vr[:,3]-=start
        A=np.array([[comb(i,j)%q for j in range(14)] for i in range(start,start+14)],np.int64)
        Y=np.ascontiguousarray(((A@Z.reshape(count,14,-1))%q).reshape(Z.shape))
        ans[:,z]=combine((Y,C,H),vr,q)
    return ans*sign[None,:]%q
def independent(A,q):
    # Fast independent-row extraction. 
    X=matrix(A.T,q)
    R,r=X.rref()
    ids=[next(i for i,c in enumerate(row) if c) for row in R.tolist()[:r]]
    return A[ids]

def qfread(M,e,n,q):
    Q,terms=fullread(M,e,n)
    U=np.zeros((1+len(terms),len(inputsF(M,e)[0])),np.int64)
    for i,row in enumerate([Q]+terms):
        for j,z in row.items():U[i,j]=z%q
    return U
def freezecheck(M,e,n=43,perha=100,q=65521,kmax=5,compare=False):
    W=qfread(M,e,n,q)
    rng=np.random.default_rng(133)
    t=monotonic();T=np.empty((0,W.shape[1]),np.int64)
    print('frozen',M,e,n,'size',W.shape[1],flush=True)
    for k in range(3,min(M,kmax)+1):
        samples0=perha if k!=5 else perha//4
        J=np.vstack([sampleF(M,n,e,k,ha,min(16,samples0-b),q,rng) for ha in haall(M,k) for b in range(0,samples0,16)])
        T=np.vstack([T,J])
        A=matrix(T,q)
        K=nullrows(A,q)
        dim=len(K)
        b=(K@W.T%q).any(axis=0).astype(int).tolist()
        print(' k',k,'rows',len(T),'rank',T.shape[1]-dim,'null',dim,'read +',b,'time',round(monotonic()-t,2),flush=True)
        if not b[0]:break
    if compare:
        s=Elim(q)
        h=s.inc(contactsF(M,e,n,3,kmax))
        j=s.inc(dict(enumerate(map(int,y))) for y in T)
        print(' compare with full',h,j,flush=True)
    return T,W
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    if args:freezecheck(*args)
    else:
        for M in [4,6,8]:
            for e in [10,8,6,4]:
                freezecheck(M,e)
