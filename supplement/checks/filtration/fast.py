"""Reduced contact measurements using independent ordinary spectator colours.
A compiled routine (north.cpp) evaluates the northern external products.
"""
from joint import *
from freeze import inputsF,PP2,fullread,arrows,Elim,pullback,localdeg
import ctypes as ct
nlib=ct.CDLL(str(Path(__file__).parent/'north.dll'))
arr=np.ctypeslib.ndpointer(dtype=np.int64,flags='C_CONTIGUOUS')
nlib.north_samples.argtypes=[ct.c_int]*8+[arr]*5
nlib.north_samples.restype=None
nlib.combine.argtypes=[ct.c_int]*6+[arr]*5
nlib.combine.restype=None
def haall(M,k):
    r=M//2
    return range(max(0,k+1-r),min(r+1,k+2)+1)

def measurements(M,n,k,ha,count,q=65521,rng=None,kind='pure',AB=None):
    assert 4<=M<=100 and M%2==0 and q<=1000003
    if rng is None:rng=np.random.default_rng(24)
    r=M//2
    m=r-1;P=2*M-2
    P1=PP2(M,n)*pow(2,-1,q)%q
    assert (P1-P)%q==0 or kind!='pure'
    F=(m+P1)%q
    h=k+2;hb=h-ha
    da=r+1-ha;db=r+1-hb
    assert da+db==M-k and min(da,db)>=0
    if AB is None:
        A=rng.integers(0,q,size=(count,da+1),dtype=np.int64)
        B=rng.integers(0,q,size=(count,db+1),dtype=np.int64)
    else:
        A,B=AB
        assert A.shape==(count,da+1) and B.shape==(count,db+1)
    Q=np.array(list(CHANNELS[k]),np.int64)
    J=np.array(list(CHANNELS[k].values()),np.int64)
    D=comb(h,3)
    out=np.zeros((count,14,P+1,D),np.int64)
    nlib.north_samples(k,q,count,da,db,ha,F,len(J),Q,J,A,B,out)
    # u,v in G_{m+1}. Embed kernel a z^i and b z^j into ordinary orbitals.
    X=np.zeros((count,r+1,h),np.int64)
    Y=X.copy()
    for j in range(ha):X[:,j:j+da+1,j]=A
    for j in range(hb):Y[:,j:j+db+1,j+ha]=B
    # D=(F+1)u-z u'+v' +(v-z u)partial.
    V=np.zeros((count,r+2,h),np.int64)
    V[:,1:]-=X;V[:,:-1]+=Y
    W=((F+1-np.arange(r+1))[None,:,None]*X)
    W[:,:r]+=np.arange(1,r+1)[None,:,None]*Y[:,1:]
    assert not ((W[:,r]+P1*V[:,r+1])%q).any()
    if kind=='pure':
        C=np.zeros((count,M+2,h),np.int64)
        t=P1*pow(r+1,-1,q)%q
        C[:,:r]=(W[:,:r]+t*np.arange(1,r+1)[None,:,None]*V[:,1:r+1])%q
        C[:,r:]=V%q
    elif kind=='monomial':
        C=np.zeros((count,M+2,h),np.int64)
        C[:,1:M:2]=W[:,:r]%q
        C[:,0:M+1:2]=V[:,:r+1]%q
        C[:,-1]=V[:,-1]%q
    elif kind=='colour':C=np.concatenate([X,Y],axis=1)
    else:raise ValueError
    H=[]
    for mask in range(1<<h):
        if mask.bit_count()!=k-1:continue
        S=tuple(t for t in range(h) if not mask>>t&1)
        H.append([*S,(-1)**(sum(S)-3)])
    return out,C,np.array(H,np.int64)

def combine(Y,req,q=65521):
    Z,C,H=Y
    d=len(H)
    count,g,h=C.shape
    M=g-2;P=2*M-2
    req=np.ascontiguousarray(req,dtype=np.int64)
    assert req.shape[1]==5 and req.min()>=0 and req[:,:3].max()<g and req[:,3].max()<14 and req[:,4].max()<=P
    out=np.empty((count,len(req)),np.int64)
    nlib.combine(h-2,q,count,P,g,len(req),H,Z,C,req,out)
    return out
def powers_used(k):
    return sorted({u for row in CHANNELS[k] for u in row})
def rawspin(s,k):
    req=[];tab=[]
    for d,(ids,pos,C) in s.blocks.items():
        for u in powers_used(k):
            j=u-d
            if j<0 or j>s.P:continue
            weights=np.array([s.weight(s.joints[i],d,j) for i in pos],np.int64)
            if not weights.any():continue
            z=len(req)
            req.extend([(*s.H[i],u,j) for i in ids])
            tab.append((pos,(C*weights[:,None]%s.q).T,z,len(req)))
    return req,tab
def samples(s,k,perha=30,seed=2026):
    req,tab=rawspin(s,k)
    rng=np.random.default_rng(seed)
    out=[]
    if not req:return np.empty((0,s.size),np.int64)
    for ha in haall(s.N,k):
        for j in range(0,perha,48):
            count=min(48,perha-j)
            Y=measurements(s.N,s.n,k,ha,count,s.q,rng)
            X=combine(Y,req,s.q)
            T=np.zeros((count,s.size),np.int64)
            for pos,V,a,b in tab:T[:,pos]+=X[:,a:b]@V
            out.append(T%s.q)
    return np.vstack(out)
def crosscheck(n,L,k,perha=20,q=p):
    t=monotonic()
    s=Spin(n,L,q)
    A=samples(s,k,perha)
    R=matrix(A,q).rank()
    print(n,L,k,A.shape,'probe',R,'time',round(monotonic()-t,2),flush=True)
    T=conv(sector(s,k),s)
    print('formal',matrix(T,q).rank(),'both',matrix(np.vstack([A,T]),q).rank(),'time',round(monotonic()-t,2),flush=True)
def pilot(n,L,perha=180,q=p,kmax=5):
    t=monotonic()
    s=Spin(n,L,q)
    j=Pair(s)
    A,w=j.data(10)
    W=Bridge(s).data(w)
    print('pilot n L',n,L,'size',s.size,'W',len(W[0]),'time',round(monotonic()-t,2),flush=True)
    prev=[]
    for k in range(3,kmax+1):
        a=samples(s,k,perha if k<5 else max(8,perha//10))
        prev.append(a)
        T=np.vstack(prev)
        r=matrix(T,q).rank()
        K=nullrows(matrix(T,q),q)
        H=K@A.T%q
        rr=matrix(H,q).rank()
        both=matrix(np.vstack([H,W.T]),q).rank()
        print(' k',k,'rT',r,'null',s.size-r,'rjoint-rT',rr,'pair union',both,'time',round(monotonic()-t,2),flush=True)
    return s,T
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    if args:pilot(*args)
    else:
        for k in range(3,7):
            crosscheck(6,2,k)
