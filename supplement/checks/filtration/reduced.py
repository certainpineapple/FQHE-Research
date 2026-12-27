"""High j contact kernel without the angular cap on the output."""
from fix import *
def looseK(n,e=6,kmax=4,q=251,seed=338,use=True):
    path=Path('cert')/f'loose_{n}_{e}_{kmax}_{q}.npy'
    t=monotonic()
    if path.exists() and use:return np.load(path)
    rng=np.random.default_rng(seed)
    a=Slab(n,e,q,max(4,kmax))
    J=cone(n,e,0)[0]
    hi=np.array([j>=2 for H,j in J])
    X=Stream(int(hi.sum()),q)
    for k in range(3,kmax+1):
        hs=list(haall(2*n,k));hs.sort(key=lambda h:abs(k+2-2*h))
        while hs:
            keep=[]
            for ha in hs:
                W=a.rows(k,ha,48,rng)
                assert not W[:,~hi].any(),k
                if X.add(W[:,hi])>=3:keep.append(ha)
            hs=keep
        print(' loose',n,e,'k',k,'rank',X.rank,'ker',X.N-X.rank,'time',round(monotonic()-t,2),flush=True)
    Z=nullbasis(X).astype(np.int64)
    R,h=matrix(Z.T,q).rref()
    K=np.array(R.tolist()[:h],np.int64).T
    np.save(path,K)
    return K
def name(H):
    return ''.join(('U','V')[h%2]+str(h//2) for h in H)
def study(n,e=6,k=4,q=251,mode=0):
    K=looseK(n,e,k,q)
    X=high(n,e)
    A,G=fix(n,e,K,q,True)
    print('loose K G A',K.shape,rmat(G,q),rmat(A,q),'G included',rmat(np.column_stack([K,G]),q)==K.shape[1],flush=True)
    ix=[i for i,v in enumerate(A) if v.any()]
    if mode==0:ix.sort(key=lambda i:(-X[i][1],X[i][0]))
    elif mode==1:ix.sort(key=lambda i:X[i])
    else:ix.sort(key=lambda i:(X[i][1],X[i][0]))
    R,h=matrix(A[ix].T,q).rref()
    L=np.array(R.tolist()[:h],np.int64)
    p=np.argmax(L!=0,axis=1)
    Y=[X[ix[i]] for i in p]
    print('pivots',' '.join(name(H)+':'+str(j) for H,j in Y),flush=True)
    def test(f):
        U=[i for i in ix if f(*X[i])]
        return len(U),rmat(A[U],q) if U else 0
    for a in range(3):
        print('holes with min',a,[test(lambda H,j:min(H)>=a and j>=b) for b in range(2,9)])
        print('at least 2 >=',a,[test(lambda H,j:H[1]>=2*a and j>=b) for b in range(2,9)])
    print('bands ≥3 high',[test(lambda H,j:min(H)>=2*a and j>=3) for a in range(6)])
    print('bands ≥2 high',[test(lambda H,j:H[1]>=2*a and j>=3) for a in range(6)])
    print('basis counts',Counter(np.sum(L!=0,axis=1).tolist()))
    if mode<0:return X,ix,L
    for r in [0,3,11,21,30,47,62,h-1]:
        if r>=h:continue
        print(' row',r,[(name(X[ix[i]][0]),X[ix[i]][1],(L[r,i]+q//2)%q-q//2) for i in np.flatnonzero(L[r])[:22]])
    return X,ix,L
if __name__=='__main__':study(*map(int,sys.argv[1:]))
