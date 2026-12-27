"""Check the trace formula and the compact jet restriction on the actual one-excitation sector."""
from oddexact import *
from itertools import product
def marked(s,H,u,j):
    # low monomial hole coordinates at the opposite pole, returned as normal spin input row
    q=s.q
    T=[]
    for h in H:
        d,b=decode(h)
        a=s.m-d
        assert d<=s.m
        if not b:
            T.append([(a,1)])
        else:
            b=[(s.m+1+s.m+1-d,-1)]
            if d>=0:b.append((a,s.P*(d+1)*pow(s.m+2,-1,q)%q))
            T.append(b)
    R=np.zeros(s.size,np.int64)
    d=s.m-u+j
    if d not in s.blocks or j>s.P or u>s.F:return R
    ids,pos,C=s.blocks[d]
    W=np.array([s.weight(s.joints[i],d,s.P-j) for i in pos],np.int64)
    for S in product(*T):
        K=tuple(a for a,b in S)
        if len(set(K))<3:continue
        i=s.ix[tuple(sorted(K))]
        assert s.shifts[i]==d
        b=np.searchsorted(ids,i)
        R[pos]+=C[:,b]*W%q*(sg(K)*prod(b for a,b in S)%q)
    return R%q
def Rspin(s):
    e=s.n-s.L;U=11-e
    if e>11:return np.zeros(s.size,np.int64)
    J=V(e,U)[0]
    R=invariant(e,s.n,U)
    W=np.zeros(s.size,np.int64)
    for i,x in R.items():
        u,H=J[i]
        W+=(x%s.q)*marked(s,H,u,wt(e,u,H))
    return W%s.q
def scan(s,T,verbose=True):
    W=Rspin(s);q=s.q
    K=nullrows(matrix(T,q),q)
    R=K@W%q
    P,w=Pair(s).data(12)
    B=Bridge(s)
    Y=B.data(w)
    Z=P@K.T%q
    m=matrix(Z,q).rank()
    a=matrix(np.column_stack([Z,Y]),q).rank()
    if a==Y.shape[1]:
        D=np.array(B.level)<=1
        y=matrix(Y[:,D],q)
        V=nullrows(y.transpose(),q)
        X=V@Z%q
        r0=matrix(X,q).rank()
        assert r0<=1
        r1=matrix(np.vstack([X,R]),q).rank()
    else:r0=r1=None
    if verbose:print('spin',s.n,s.L,'size',s.size,'ker',len(K),'P',m,'union',a,'test nonzero',bool(R.any()),'double',r0,'joint',r1,flush=True)
    return R
def smallcross(n,L):
    T=np.load(f'qT_{n}_{L}.npy')
    return scan(Spin(n,L,p),T)

def testhigh(n,e,q=251,kmax=5):
    t=monotonic()
    from rankblock import Stream
    s=Spin(n,n-e,q)
    W=Rspin(s)
    S=Stream(s.size,q)
    rng=np.random.default_rng(275)
    P,w=Pair(s).data(9)
    B=Bridge(s);Y=B.data(w)
    V0=nullrows(matrix(Y[:,np.array(B.level)<=1].T,q),q)
    print('high',n,e,s.size,flush=True)
    for k in range(3,kmax+1):
        req,tab=rawspin(s,k)
        hs=list(haall(s.N,k))
        while hs:
            nxt=[]
            for ha in hs:
                count=32
                T=np.zeros((count,s.size),np.int64)
                X=combine(measurements(s.N,s.n,k,ha,count,s.q,rng),req,q)
                for pos,Z,a,b in tab:T[:,pos]+=X[:,a:b]@Z
                if S.add(T%q)>=8:nxt.append(ha)
            hs=nxt
        R=S.apply(np.vstack([W,V0@P%q])).astype(np.int64)
        a=matrix(R[1:],q).rank()
        b=matrix(R,q).rank()
        print(' k',k,'rank',S.rank,'test contributes',int(R[0].any()),'double',a,'joint',b,'time',round(monotonic()-t,2),flush=True)
        if b<=1 and k>=4:break
if __name__=='__main__':
    for n,L in [(6,2),(6,0),(7,3),(7,1),(8,4),(8,2),(8,0)]:smallcross(n,L)
    for n,e in [(9,8),(9,6),(11,6),(12,6)]:testhigh(n,e)
