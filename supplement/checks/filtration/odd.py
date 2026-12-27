"""Universal compact restrictions with all monomial rows up to a fixed shift."""
from rankblock import Stream
from fast import *
from edge import shift,wt,invariant,V,HWv,leaf,Lplus,diag_sym
from itertools import product
from collections import defaultdict
def compactorders(M):
    assert M%2==1
    return M//2+1,M//2+2
@cache
def inp(M,e):
    ret=[]
    for H in combinations(range(M+2),3):
        for j in range(2*M-1):
            u=j+shift(H)-e+1
            if u>=0:ret.append((u,H,j))
    return ret,{t:i for i,t in enumerate(ret)}
def weights(M,k):
    r,s=compactorders(M)
    return range(max(0,k+2-s),min(k+2,r)+1)
@cache
def map0(M,q):
    h=2*M-2
    P=np.array([[comb(i,j)*(-1)**(i-j) if j<=i else 0 for j in range(h+1)] for i in range(h+1)],dtype=np.int64)%q
    C=np.zeros((M+2,M+2),np.int64)
    for i in range(M+2):
        for j in range(i%2,i+1,2):C[j,i]=comb(i//2,j//2)*(-1)**((i-j)//2)
    return P,C%q
def sample(M,e,k,ha,count,q,rng):
    r,s=compactorders(M)
    P=2*M-2;h=k+2;hb=h-ha;D=comb(h,3)
    da,db=r-ha,s-hb
    a=rng.integers(0,q,(count,da+1),np.int64)
    b=rng.integers(0,q,(count,db+1),np.int64)
    Q=np.array(list(CHANNELS[k]),np.int64)
    J=np.array(list(CHANNELS[k].values()),np.int64)
    Z=np.zeros((count,14,P+1,D),np.int64)
    nlib.north_samples(k,q,count,da,db,ha,-1,len(J),Q,J,a,b,Z)
    # E_m monomial rows in x-1
    C=np.zeros((count,M+2,h),np.int64)
    for j in range(ha):C[:,2*j+1:2*(j+da+1):2,j]=a
    for j in range(hb):C[:,2*j:2*(j+db+1):2,ha+j]=b
    C[:,1::2]+=np.arange(1,s)[None,:,None]*C[:,2::2]
    H=[]
    for mask in range(1<<h):
        if mask.bit_count()!=k-1:continue
        S=tuple(t for t in range(h) if not mask>>t&1)
        H.append([*S,(-1)**(sum(S)-3)])
    H=np.array(H,np.int64)
    B,U=map0(M,q)
    C=(U@C)%q
    Z=((Z.transpose(0,1,3,2)@B)%q).transpose(0,1,3,2)
    req=np.array([(*H,u,j) for u,H,j in inp(M,e)[0]],np.int64)
    ans=np.zeros((count,len(req)),np.int64)
    for start in range(0,int(req[:,3].max())+1,14):
        z=(req[:,3]>=start)&(req[:,3]<start+14)
        if not z.any():continue
        A=np.array([[comb(i,j)%q for j in range(14)] for i in range(start,start+14)],np.int64)
        Y=np.ascontiguousarray(((A@Z.reshape(count,14,-1))%q).reshape(Z.shape))
        vr=req[z].copy();vr[:,3]-=start
        ans[:,z]=combine((Y,C,H),vr,q)
    return ans
def lowers_odd(M,e,n,q):
    _,idx=inp(M,e)
    P=4*n-2;m=n-1;F=5*n-3
    for H in combinations(range(M),3):
        for j in range(2*M-2):
            u=j-e+2+shift(H)
            if u<0:continue
            Z=defaultdict(int)
            if u:Z[idx[u-1,H,j]]+=F-u+1
            Z[idx[u,H,j+1]]-=P-j
            for i,h in enumerate(H):
                d,b=decode(h)
                terms=[(h+2,m+b-d)]
                if b:terms.append((h+1,-P))
                for a,t in terms:
                    if a in H:continue
                    K=H[:i]+(a,)+H[i+1:]
                    Z[idx[u,tuple(sorted(K)),j]]-=t*sg(K)
            yield Z
def testrows(M,e,n,q=251):
    _,idx=inp(M,e)
    J=11-e
    T=V(e,J)[0]
    A=invariant(e,n,J)
    W=[]
    z=np.zeros(len(idx),np.int64)
    for i,v in A.items():
        u,H=T[i]
        z[idx[u,H,wt(e,u,H)]]=v%q
    W.append(z)
    for S in (0,1):
        for a in range(J+1):
            v=HWv(n-e,e-4,a)
            b=leaf(e+a,v,S)
            for l in range(a-1,-1,-1):b=Lplus(b,e+l)
            z=np.zeros(len(idx),np.int64)
            for (u,H),c in b.items():z[idx[u,H,wt(e,u,H)]]=c%q
            W.append(z)
    return np.vstack(W)
def stats(M,e,n=43,q=251,kmax=5,low=0,seed=275,limit=0):
    from probe2 import addrows
    t=monotonic()
    W=testrows(M,e,n,q)
    S=Stream(W.shape[1],q)
    rng=np.random.default_rng(seed)
    print('M e',M,e,'inputs',S.N,'low',low,flush=True)
    if low:
        addrows(S,lowers_odd(M,e,n,q))
        print('lower rank',S.rank,'null',S.N-S.rank,'t',round(monotonic()-t,2),flush=True)
    for k in range(3,min(kmax,M)+1):
        hs=list(weights(M,k));j=0
        while hs:
            drop=[]
            for ha in hs:
                A=sample(M,e,k,ha,48,q,rng)
                if S.add(A)<5:drop.append(ha)
            hs=[x for x in hs if x not in drop]
            j+=48
            if limit and j>=limit:break
        b=S.adds(W)
        print(' k',k,'g',S.processed,'rank',S.rank,'null',S.N-S.rank,'read',b,'t',round(monotonic()-t,2),flush=True)
        if not b[0]:break
    return S,W
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    if args:stats(*args)
    else:
        for M in (5,7,9):
            for e in (10,8,6):
                for low in (0,1):
                    stats(M,e,43,251,5,low)
