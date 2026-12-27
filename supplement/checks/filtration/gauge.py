"""Cut down the highest-weight problem by dropping t=0,1. 
Identify label dependence of the surviving amplitudes after contact screens."""
from weight import *
from bands import nullbasis
from collections import Counter
def rmat(A,q):
    return matrix(np.array(A,np.int64)%q,q).rank() if min(A.shape) else 0
def cacheK(n,e=6,kmax=4,q=251,seed=275,use=1):
    path=Path('cert')/f'pilotK_{n}_{e}_{kmax}_{q}.npy'
    t=monotonic()
    if path.exists() and use:return np.load(path)
    rng=np.random.default_rng(seed)
    a=Slab(n,e,q,kmax)
    J=cone(n,e,0)[0]
    b0=np.array([j<2 for _,j in J])
    print('sector',n,e,'raw',len(J),'ordinary candidates',b0.sum(),'G',rmat(a.G,q),'G low',rmat(a.G[:,b0],q),'Rlo',bool(a.R[:,b0].any()),flush=True)
    X=Stream(len(J),q)
    X.add(a.G)
    for k in range(3,kmax+1):
        hs=list(haall(2*n,k));hs.sort(key=lambda h:abs(k+2-2*h))
        while hs:
            keep=[]
            for ha in hs:
                W=a.rows(k,ha,48,rng)
                assert not W[:,b0].any(),k
                if X.add(W)>=3:keep.append(ha)
            hs=keep
        print(' k',k,'r',X.rank,'ker',X.N-X.rank,'R',X.adds(a.R),'t',round(monotonic()-t,2),flush=True)
    Z=nullbasis(X)[~b0].astype(np.int64)
    R,h=matrix(Z.T,q).rref()
    K=np.array(R.tolist()[:h],np.int64).T
    print(' high only',K.shape,'t',round(monotonic()-t,2),flush=True)
    np.save(path,K)
    return K
def high(n,e=6):
    return [(H,j) for H,j in cone(n,e,0)[0] if j>=2]
def learn(n,e=6,kmax=4,q=251):
    K=cacheK(n,e,kmax,q)
    X=high(n,e)
    M={H:i for i,(H,j) in enumerate(X)}
    js=np.array([j for H,j in X])
    G=np.array([H for H,j in X])
    ic=(G%2).sum(axis=1)
    h=G//2
    flags=np.any(K,axis=1)
    def row(b):return int(sum(b)),int(sum(b&flags)),rmat(K[b],q)
    print('n',n,'full',row(js>0),'by colour', [row(ic==i) for i in range(4)],flush=True)
    print('by j',[(i,*row(js==i)) for i in range(2,max(js)+1)],flush=True)
    print('thresholds min',[(i,*row((h.min(axis=1)>=i)&(js>=i))) for i in range(n//2+2)],flush=True)
    print('full j>=',[(i,rmat(K[js>=i],q)) for i in range(2,max(js)+1)],flush=True)
    print('by smallest',[(i,*row(h[:,0]==i)) for i in range(0,n//2+1)],flush=True)
    ix=np.argmax(K!=0,axis=0)
    print('pivot',[(X[i][0],X[i][1]) for i in ix[:130]],flush=True)
    # test shapes at fixed other holes
    for drop in [0,1,2]:
        for degree in [1,2,3,4]:
            T=[];left=[]
            for (H,j),v in zip(X,K):
                m=H[drop]
                if j<degree+2:continue
                if m+2*degree>2*n+1:continue
                if any(z>m and z<=m+2*degree for z in H):continue
                U=sum(((-1)**a)*comb(degree,a)*K[M[H[:drop]+(m+2*a,)+H[drop+1:]]] for a in range(degree+1))%q
                T.append(U)
                if U.any():left.append((H,j,U))
            print('shift',drop,degree,'count',len(T),'rank',rmat(np.array(T),q),'nonzero',len(left),flush=True)
    return K
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    if args:learn(*args)
    else:
        for n in [11,12,15]:learn(n)
