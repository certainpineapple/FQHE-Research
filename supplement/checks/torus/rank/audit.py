"""Consistency checks, independent of the merge and ladder implementations."""
from test import *
def derivative(B,X):
    # Ordinary Slater labels, one mask for each target exponent tuple.
    b=(1<<B).sum(1)
    assert len(np.unique(b))==len(b) and np.all(np.diff(B)>0)
    z=[]
    for i in range(B.shape[1]):
        m=(B[:,i]>0 if i==0 else B[:,i]>B[:,i-1]+1)
        z.append(b[m]-(1<<(B[m,i]-1)))
    U=np.unique(np.concatenate(z))
    Y=np.zeros((len(U),X.shape[1]),np.int64)
    for i,w in enumerate(z):
        m=(B[:,i]>0 if i==0 else B[:,i]>B[:,i-1]+1)
        Y[np.searchsorted(U,w)]+=X[m]*B[m,i,None]
    assert not (Y%P).any()
    return len(U)
def det(A):
    # Simultaneous determinants with row pivoting.
    v0=np.ones(len(A),np.int64)
    for i in range(A.shape[1]):
        J=np.flatnonzero(A[:,i,i]==0)
        w=i+np.argmax(A[J,i:,i]!=0,axis=1)
        A[J,i],A[J,w]=A[J,w].copy(),A[J,i].copy()
        v0[J]*=-1
        v0=v0*A[:,i,i]%P
        factor=A[:,i+1:,i]*inverses[A[:,i,i],None]%P
        A[:,i+1:,i+1:] = (A[:,i+1:,i+1:]-factor[:,:,None]*A[:,i,None,i+1:])%P
    return v0
inverses=np.array([0]+[pow(i,-1,P) for i in range(1,P)],np.int64)
def confluent(B,X,C,Y,x,y):
    # y[0]=0 forces the powers 0,1,2 in a nonzero Slater determinant.
    I=B[:,2]==2
    M=np.array([[pow(q,n,P) for q in x]+
        [comb(n,j)*pow(r,n-j,P)%P for r in y[1:] for j in (0,1,2)]
        for n in range(30)],np.int64)
    val=det(M[B[I,3:]])@X[I]%P
    den=1
    for a,b in combinations(y,2):den=den*pow(b-a,21,P)%P
    for a in x:
        for b in y:den=den*pow(b-a,5,P)%P
    h=det(M[C[:,:4],:4])
    for i,q in enumerate(y,4):
        h=h*np.array([pow(q,j,P) for j in range(32)],np.int64)[C[:,i]]%P
    lhs=h@Y%P*den%P
    assert val.any() and np.array_equal(lhs,val*4%P) or (val.any() and np.array_equal(lhs,-val*4%P))
    return 4 if np.array_equal(lhs,val*4%P) else -4
def merge_check(t):
    L=np.load(f'p{t}.npz');B=L['B'];X=L['X'].astype(np.int64)
    R=np.load(f'H{t}.npz');C=R['B'];Y=R['X'].astype(np.int64)
    assert np.all(B.sum(1)==t) and np.all(C.sum(1)==t-132)
    n=derivative(B,X)
    assert len(v.piv(X))==Y.shape[1]==len(v.piv(Y))
    # Different labelled orders in y all have the same coefficient.
    f=dict(zip(map(tuple,C.tolist()),Y))
    d=defaultdict(int)
    for b,a in f.items():
        assert np.array_equal(f[b[:4]+(b[6],b[4],b[5])],a)
        assert np.array_equal(f[b[:4]+(b[5],b[4],b[6])],a)
        for i,v0 in enumerate(b):
            if v0 and (i==0 or i>=4 or b[i-1]+1<v0):
                d[b[:i]+(v0-1,)+b[i+1:]]+=v0*a
    assert not (np.array(list(d.values()))%P).any()
    ratios={confluent(B,X,C,Y,x,y) for x,y in [
        ([1,3,4,9],[0,2,5]),([7,8,9,10],[0,1,11]),([11,29,43,59],[0,19,23])]}
    assert len(ratios)==1
    print('degree',t,'all derivative rows',n,'confluent factor',ratios,flush=True)
def complete_check(t):
    A=np.load(f'high{t}.npz');C=np.load(f'low{t}.npz')
    Z=mm(np.vstack([A['X'],C['X']]),np.load(f'klow{t}.npy'))
    B=np.vstack([A['B'],C['B']])
    assert np.all(B.sum(1)==t+40) and len(v.piv(Z))==Z.shape[1]
    # For each ordered target y, sum all contributions from its three positions.
    f=dict(zip(map(tuple,B.tolist()),Z))
    assert len(f)==len(B)
    targets=set()
    for b in f:
        for i,z in enumerate(b):
            if z and (i==0 or i>=5 or b[i-1]+1<z):
                a=list(b);a[i]-=1
                targets.add(tuple(a[:5]+sorted(a[5:])))
    for b in targets:
        c=np.zeros(Z.shape[1],np.int64)
        for i,z in enumerate(b):
            if i<4 and b[i+1]==z+1:continue
            a=list(b);a[i]+=1
            c+=(z+1)*f.get(tuple(a[:5]+sorted(a[5:])),0)
        assert not (c%P).any()
    print('d',t,'all completed derivative rows',len(targets),flush=True)
if __name__=='__main__':
    for t in (164,165,166):merge_check(t)
    for t in (8,9):complete_check(t)
