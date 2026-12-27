"""Coherent ordinary spectator pairs at the roots of 1+lambda*z^D.
M=2r active, D=n-r. The seven possible shifts in the Hodge holes and the
dummy input t consist of three copies and four copies of the same polynomial.
"""
from probe2 import *
from freezeprobe import translate
from freeze import flat
from math import prod
import ctypes as ct
gaplib=ct.CDLL(str(Path(__file__).parent/'gap.dll'))
gaplib.north_samples.argtypes=[ct.c_int]*8+[arr]*6
gaplib.north_samples.restype=None
@cache
def labelsG(M,e,n):
    a=M//2;d=n-a;P=2*M-2;F=5*n-3
    data=[]
    for B in range(8):
        g=[]
        for H in combinations(range(M+2),3):
            R=tuple(i for i in range(M+2) if i not in H)
            s=sum(orb(M,h) for h in H)
            for j in range(P+1):
                u=j+s-e+1+B*d
                if 0<=u<=F:g.append((*H,u,j,sg(H+R)))
        if g:data.append((B,np.array(g,np.int64)))
    return data
@cache
def base_index(M,e,n):
    _,ix=inputsF(M,e)
    A=labelsG(M,e,n)[0][1]
    ids=[]
    for a in A:
        H=a[:3]
        ids.append(ix[a[3],tuple(i for i in range(M+2) if i not in H),a[4]])
    return np.argsort(ids)
def polys(r,d,q,beta):
    ns=len(r)
    h=(r[:,None]*np.array([comb(d,i)%q for i in range(15)])[None,:])%q
    h[:,0]=1
    L=np.zeros((ns,14),np.int64)
    G=L.copy();G[:,0]=1
    for i in range(14):
        L[:,i]=((i+1)*h[:,i+1]-(L[:,:i]*h[:,i:0:-1]).sum(axis=1))%q
        if i:G[:,i]=(-5*pow(i,-1,q)*(L[:,:i]*G[:,i-1::-1]).sum(axis=1))%q
    return (L*(4-beta))%q,G
def sampleG(M,n,e,k,ha,count,q,rng,beta=None,fixedr=None):
    if beta is None:beta=pow(2,-1,q)
    d=n-M//2; w=M//2
    m=w-1;P=2*M-2;P1=(4*n-2-beta*d)%q
    F=(P1+m)%q
    h=k+2;hb=h-ha
    da=w+1-ha;db=w+1-hb
    a=rng.integers(0,q,size=(count,da+1),dtype=np.int64)
    b=rng.integers(0,q,size=(count,db+1),dtype=np.int64)
    r=rng.integers(2,q,size=count,dtype=np.int64) if fixedr==None else np.full(count,fixedr,np.int64)
    T,g=polys(r,d,q,beta)
    X=np.zeros((count,w+1,h),np.int64)
    Y=X.copy()
    for j in range(ha):X[:,j:j+da+1,j]=a
    for j in range(hb):Y[:,j:j+db+1,j+ha]=b
    V=np.zeros((count,w+2,h),np.int64)
    V[:,1:]-=X;V[:,:-1]+=Y
    W=((F+1-np.arange(w+1))[None,:,None]*X)
    W[:,:w]+=np.arange(1,w+1)[None,:,None]*Y[:,1:]
    C=np.zeros((count,M+2,h),np.int64)
    C[:,1:M:2]=W[:,:w]%q
    C[:,0:M+1:2]=V[:,:w+1]%q
    C[:,-1]=V[:,-1]%q
    H=[]
    for mask in range(1<<h):
        if mask.bit_count()!=k-1:continue
        S=tuple(t for t in range(h) if not mask>>t&1)
        H.append([*S,(-1)**(sum(S)-3)])
    H=np.array(H,np.int64)
    Q=np.array(list(CHANNELS[k]),np.int64)
    J=np.array(list(CHANNELS[k].values()),np.int64)
    Z=np.zeros((count,14,P+1,len(H)),np.int64)
    gaplib.north_samples(k,q,count,da,db,ha,F,len(J),Q,J,a,b,Z,T)
    B,R,U=translate(M,q)
    C=((R+U*P1)%q@C)%q
    Z=((Z.transpose(0,1,3,2)@B)%q).transpose(0,1,3,2)
    # expand the common h^{-5} of the free particle
    A=np.zeros((count,14,14),np.int64)
    for i in range(14):A[:,i,i:]=g[:,:14-i]
    Z=(A@Z.reshape(count,14,-1))%q
    result=[]
    for c,req in labelsG(M,e,n):
        z=np.ones(count,np.int64)
        for i in range(c):z=z*r%q
        for i in range(5-c):z=z*(1-r)%q
        assert c<=5
        ans=np.zeros((count,len(req)),np.int64)
        for start in range(int(req[:,3].min()),int(req[:,3].max())+1,14):
            tags=(req[:,3]>=start)&(req[:,3]<start+14)
            if not tags.any():continue
            vr=req[tags,:5].copy()
            vr[:,3]-=start
            L=np.array([[comb(i,j)%q for j in range(14)] for i in range(start,start+14)],np.int64)
            out=np.ascontiguousarray(((L@Z)%q).reshape(count,14,P+1,len(H)))
            ans[:,tags]=combine((out,C,H),vr,q)
        ans=ans*req[:,5][None,:]*z[:,None]%q
        if c==0:ans=ans[:,base_index(M,e,n)]
        result.append(ans)
    return np.concatenate(result,axis=1)

def probeG(M,e,n=43,q=251,kmax=5,low=1,seed=312,maxiter=0):
    t=monotonic()
    rng=np.random.default_rng(seed)
    d=n-M//2
    assert 5*n-3<q
    labs=labelsG(M,e,n)
    N=sum(len(z) for b,z in labs)
    B=qfread(M,e,n,q)
    W=np.zeros((len(B),N),np.int64);W[:,:B.shape[1]]=B
    print('gap M e n',M,e,n,'size',N,'by level',[len(a) for _,a in labs],flush=True)
    S=Stream(N,q)
    for k in range(3,min(kmax,M)+1):
        hs=list(haall(M,k));it=0
        while hs:
            nxt=[]
            for ha in hs:
                Y=sampleG(M,n,e,k,ha,48,q,rng)
                d0=S.add(Y)
                if d0>4:nxt.append(ha)
            hs=nxt
            it+=1
            if maxiter and it>=maxiter:break
        v=S.adds(W)
        print(' k',k,'rank',S.rank,'null',N-S.rank,'test',v,'t',round(monotonic()-t,2),flush=True)
        if not v[0]:break
    if low:
        addrows(S,lowers(M,e,n,q))
        print(' low rank',S.rank,'null',N-S.rank,'test',S.adds(W),'t',round(monotonic()-t,2),flush=True)
    return S,W
def check(M=6,e=8,n=43,q=251):
    k=4; count=11
    A=sampleF(M,n,e,k,2,count,q,np.random.default_rng(24))
    G=sampleG(M,n,e,k,2,count,q,np.random.default_rng(24),fixedr=0)
    assert not (A-G[:,:A.shape[1]]).any() and not G[:,A.shape[1]:].any()
if __name__=='__main__':
    check()
    args=list(map(int,sys.argv[1:]))
    if args:probeG(*args)
    else:
        for M,e in [(4,6),(6,6),(6,8),(6,4)]:probeG(M,e)
