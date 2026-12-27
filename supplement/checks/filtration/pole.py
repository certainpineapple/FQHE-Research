"""Two-pole windows. Keep powers near 0 and n in each of the two ordinary
colours, together with the matching clusters of powers of the high input."""
from probe2 import *
from edge import invariant,wt,V
from tri import prodT
import ctypes as ct
from math import prod
from functools import cache
plib=ct.CDLL(str(Path(__file__).parent/'pole.dll'))
plib.north_samples.argtypes=nlib.north_samples.argtypes
plib.north_samples.restype=None

def shiftc(H):return sum(i//2-i%2 for i in H)
def power(n,e,H,j):return j+shiftc(H)-e+1
def band(n,s,H):return sum(i//2>=n-s for i in H)
def jr(n,r,s,a):return (a*(n-s),a*n+(4-a)*r-2)
@cache
def spaces(n,e,r,s,B):
    label=tuple(2*i+j for i in list(range(r+1))+list(range(n-s,n+1)) for j in range(2))
    result={};offset=0;ix={}
    for d in range(B+1):
        for a in range(max(0,d-3),min(d,4)+1):
            j0,j1=jr(n,r,s,a)
            if j0>j1:continue
            seen=[]
            for H in combinations(label,3):
                if band(n,s,H)!=d-a:continue
                for j in range(j0,j1+1):
                    u=power(n,e,H,j)
                    if u<0 or u>5*n-3:continue
                    assert (H,j) not in ix
                    ix[H,j]=offset+len(seen)
                    seen.append([*H,u,j-j0])
            if seen:
                result[d,a]=(offset,np.array(seen,np.int64))
                offset+=len(seen)
    return ix,result
def lowerP(n,e,r,s,B):
    ix,_=spaces(n,e,r,s,B)
    F=5*n-3;P=4*n-2
    for H,j in ix:
        u=power(n,e,H,j)+1
        if u>F:continue
        z=defaultdict(int)
        if j<P:
            if (H,j+1) not in ix:continue
            z[ix[H,j+1]]-=P-j
        z[ix[H,j]]+=F-u+1
        good=True
        for a,h in enumerate(H):
            i,b=divmod(h,2)
            opts=[(h+2,n-i)]
            if b:opts.append((h-1,-1))
            for m,t in opts:
                if not t or m in H:continue
                J=H[:a]+(m,)+H[a+1:]
                key=tuple(sorted(J)),j
                if key not in ix:good=False;break
                z[ix[key]]-=sg(J)*t
        if good:yield z
    # u=0 arises only at j=jt-1 for a column with u=0,jt>=1
    for H,jt in ix:
        if power(n,e,H,jt)!=0 or not jt:continue
        j=jt-1;z=defaultdict(int);z[ix[H,jt]]-=P-j
        good=True
        for a,h in enumerate(H):
            i,b=divmod(h,2)
            opts=[(h+2,n-i)]
            if b:opts.append((h-1,-1))
            for m,t in opts:
                if not t or m in H:continue
                J=H[:a]+(m,)+H[a+1:]
                key=tuple(sorted(J)),j
                if key not in ix:good=False;break
                z[ix[key]]-=sg(J)*t
        if good:yield z

def readP(n,e,r,s,B,q=251):
    ix,_=spaces(n,e,r,s,B)
    v=V(e,11-e)[0];R=invariant(e,n,11-e)
    result=np.zeros((1,len(ix)),np.int64)
    for i,z in R.items():
        u,H=v[i];j=wt(e,u,H)
        T=[]
        for h in H:
            d,b=decode(h)
            F=5*n-3
            if b:T.append([(2*d,-d-1),(2*d+3,F+1-d)])
            else:T.append([(2*d,1),(2*d+3,1)])
        for c in product(*T):
            w=prod(y for a,y in c)
            if not w:continue
            S=tuple(a for a,y in c)
            if len(set(S))<3:continue
            result[0,ix[tuple(sorted(S)),j]]+=(w*sg(S)*z)%q
    return result%q

@cache
def binomtrans(n,L,q,negative=False):
    return np.array([[comb(i,j)*((-1)**(i-j) if negative and i>=j else 1)%q for j in range(L+1)] for i in range(n+1)],np.int64)
@cache
def interp(L,q):
    A=np.array([[pow(z,j,q) for j in range(L+1)] for z in range(L+1)],np.int64)
    return np.array([[int(x) for x in row] for row in matrix(A,q).inv().tolist()],np.int64)
def genAB(n,r,s,ha,count,q,rng):
    d=n+1-ha
    lo=r+1-ha
    z=n-s
    A=np.zeros((count,2,n+2),np.int64)
    if lo>=0:A[:,0,:lo+1]=rng.integers(0,q,(count,lo+1),dtype=np.int64)
    if d>=z:A[:,1,z:d+1]=rng.integers(0,q,(count,d-z+1),dtype=np.int64)
    return A
def core(n,k,ha,A,B,bmax,q):
    cnt=len(A);s=k-1
    H=k+2;D=comb(H,3)
    # For the Taylor coefficients through bmax interpolate in the band-count scalar.
    L=5*(k-1) if bmax>0 else 0
    def build(Z):
        Y=Z@binomtrans(n+1,14,q)%q
        return ((Y[None,:,0,:]+Y[None,:,1,:]*np.arange(L+1)[:,None,None])%q).reshape(-1,15)
    X=build(A);Y=build(B)
    Q=np.array(list(CHANNELS[k]),np.int64)
    J=np.array(list(CHANNELS[k].values()),np.int64)
    x=np.zeros((len(X),14,57+2*s,D),np.int64)
    plib.north_samples(k,q,len(X),14,14,ha,5*n-3,len(J),Q,J,X,Y,x)
    ix=np.array(powers_used(k))
    x=x[:,:,:2*s+1,:][:,ix]
    Z=(interp(L,q)[:bmax+1]@x.reshape(L+1,-1))%q
    Z=Z.reshape(bmax+1,cnt,len(ix),2*s+1,D)
    # t-1 -> t
    Z=(Z.transpose(0,1,2,4,3)@binomtrans(2*s,2*s,q,True))%q
    return Z.transpose(0,1,2,4,3)
def hodgeP(n,k,ha,A,B,q):
    h=k+2
    C=np.zeros((len(A),2*n+2,h),np.int64)
    for i in range(h):
        color=i>=ha
        m=i-ha if color else i
        S=(B if color else A).sum(axis=1)
        for v in range(m+1):
            C[:,int(color)+2*v::2,i]+=S[:,:n+1-v]*(comb(m,v)*(-1)**(m-v))
    H=[]
    for mask in range(1<<h):
        if mask.bit_count()!=k-1:continue
        t=tuple(j for j in range(h) if not mask>>j&1)
        H.append([*t,(-1)**(sum(t)-3)])
    return C%q,np.array(H,np.int64)

def sampleP(n,e,r,s,Bmax,k,ha,count,q,rng,lev):
    ix,W=spaces(n,e,r,s,Bmax)
    A=genAB(n,r,s,ha,count,q,rng)
    B=genAB(n,r,s,k+2-ha,count,q,rng)
    result=np.zeros((count,len(ix)),np.int64)
    high=bool(A[:,1].any() or B[:,1].any())
    if not high and lev>0:return result
    Z=core(n,k,ha,A,B,lev,q)
    C,H=hodgeP(n,k,ha,A,B,q)
    ab=prodT(A.sum(axis=1),B.sum(axis=1),q)
    T=prodT(ab,ab,q)
    ixu=powers_used(k)
    nb=len(ixu)
    D=comb(k+2,3)
    for (d,a),(offset,req) in W.items():
        if d>lev or lev-d>=len(Z):continue
        j0,j1=jr(n,r,s,a)
        size=j1-j0+1
        L=T[:,j0:j0+size-2*(k-1)]
        if not L.any():continue
        V=prodT(L[:,:,None,None],Z[lev-d].transpose(0,2,1,3),q)
        V=V.transpose(0,2,1,3)
        assert V.shape[2]==size
        for start in range(int(req[:,3].min()),int(req[:,3].max())+1,14):
            ids=np.flatnonzero((req[:,3]>=start)&(req[:,3]<start+14))
            if not len(ids):continue
            P=req[ids].copy();P[:,3]-=start
            S=np.array([[comb(i,j)%q for j in ixu] for i in range(start,start+14)],np.int64)
            U=np.ascontiguousarray(((S@V.reshape(count,nb,-1))%q).reshape(count,14,size,D))
            out=np.empty((count,len(ids)),np.int64)
            nlib.combine(k,q,count,size-1,C.shape[1],len(ids),H,U,C,P,out)
            result[:,offset+ids]=out
    return result

def tester(n,e,r,s,B=1,kmax=4,low=1,q=251,limit=0,seed=994):
    t=monotonic()
    ix,W=spaces(n,e,r,s,B)
    R=readP(n,e,r,s,B,q)
    rng=np.random.default_rng(seed)
    T=Stream(len(ix),q)
    print('polar',n,e,r,s,B,'size',T.N,'bands',[len(y[1]) for y in W.values()],flush=True)
    if low:
        addrows(T,lowerP(n,e,r,s,B))
        print('lower',T.rank,'null',T.N-T.rank,'time',round(monotonic()-t,2),flush=True)
    for lev in range(B+1):
        for k in range(3,kmax+1):
            j=0
            hs=[ha for ha in range(k+3) if max(ha,k+2-ha)<=r+1 and (not lev or min(ha,k+2-ha)<=s+1)]
            while hs:
                nxt=[]
                for ha in hs:
                    A=sampleP(n,e,r,s,B,k,ha,24,q,rng,lev)
                    if T.add(A)>=4:nxt.append(ha)
                hs=nxt;j+=24
                if limit and j>=limit:break
            print('lev,k',lev,k,'rank',T.rank,'null',T.N-T.rank,'test',T.adds(R),'t',round(monotonic()-t,2),flush=True)
            if not T.adds(R)[0]:return T,R
    return T,R
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    if args:tester(*args)
    else:
        for s in (0,1,2,3):
            tester(43,6,3,s)
