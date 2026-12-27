"""Proof for the remaining five free coordinates. Deterministic F_65521 witnesses."""
from residues import *
from cert15 import data
from pathlib import Path
import ctypes as ct
if not __debug__:raise RuntimeError('Run with assertions enabled')
lib=ct.CDLL(str(Path(__file__).resolve().with_name('jets.dll')))
Int=np.ctypeslib.ndpointer(np.int32,flags='C_CONTIGUOUS')
lib.jet_rows.argtypes=[ct.c_int,ct.c_int,Int,ct.c_int,Int,Int]
lib.jet_rows.restype=None
def differentiate(B,X):
    R=defaultdict(int)
    for b,x in zip(B,X):
        for i,v in enumerate(b):
            if v and (not i or b[i-1]+1<v):
                R[b[:i]+(v-1,)+b[i+1:]]+=v*x
    return np.array(list(R.values()))%P
@lru_cache(None)
def image(l,e):
    # Primaries only. Lower degrees times powers of sum(z) will be adjoined later.
    w=(1,8,18)[e]
    if l==2:
        a,X=data(9,71+e)
        B=[tuple(b)for b in a.tolist()]
        if e:X=X@null(differentiate(B,X))%P
        assert X.shape[1]==w
        D={b[3:]:x for b,x in zip(B,X)if b[2]==2 and x.any()}
    else:
        R=np.load(v.here/f'v{137+e}.npz')
        B=R['B'];I=B[:,2]==2
        X=R['X'][I,:w].astype(np.int64)
        D={tuple(b):x for b,x in zip(B[I,3:].tolist(),X)if x.any()}
    # The last triple is at zero. In E_l the other centers are arbitrary.
    for r in range(l-1):
        n=3*(l-r)
        U=defaultdict(int)
        for b,x in D.items():
            for i,j,k in combinations(range(n),3):
                a,c,d=b[i],b[j],b[k]
                t=b[:i]+b[i+1:j]+b[j+1:k]+b[k+1:]+(a+c+d-3,)
                U[t]+=((-1)**(i+j+k)*(c-a)*(d-a)*(d-c))*x
        D={t:y%P for t,y in U.items()if (y%P).any()}
    return np.array(list(D),np.int64),np.array(list(D.values()),np.int64)
def delta(a):
    return prod(y-x for x,y in combinations(a,2))
def targets(Z,l):
    # Three x coordinates and l center offsets in each row. Translation by -Y_l.
    S=Z.tolist()
    sumz=np.array([sum(r[:3])+3*sum(r[5:5+l]) for r in S],np.int64)
    pts=np.array([[x-r[4+l]for x in r[:3]+r[5:4+l]] for r in S])%P
    coeff=[]
    for r in S:
        X=r[:3];Y=r[5:5+l]
        assert len(set(X+Y))==3+l
        d=pow(delta(Y),21,P)*pow(prod(a-b for a in Y for b in X),7,P)%P
        coeff.append(delta(X)*pow(d,-1,P)%P)
    coeff=np.array(coeff,np.int64)
    powers=[np.ones_like(pts)]
    for i in range(82):powers.append(powers[-1]*pts%P)
    Pts=np.stack(powers,axis=2)
    V=[]
    for e in range(3):
        B,X=image(l,e)
        assert max(B.ravel())<Pts.shape[2]
        T=np.zeros((len(S),len(B)),np.int64)
        for perm in permutations(range(3)):
            s=(-1)**sum(a>b for a,b in combinations(perm,2))
            y=s
            for i,j in enumerate(perm):y=y*Pts[:,i,B[:,j]]%P
            T+=y
        T%=P
        for i in range(3,l+2):T=T*Pts[:,i,B[:,i]]%P
        V.append((T@X%P)*coeff[:,None]%P)
    tests=[]
    for e in range(3):
        A=np.column_stack([V[i]*(sumz**(e-i)%P)[:,None]%P for i in range(e+1)])
        I=v.piv(A)
        assert len(I)==A.shape[1]==(1,9,27)[e]
        tests.append((I,A@v.inverse(A[I])%P))
    return tests
@lru_cache(None)
def pack(l,n):
    rng=np.random.default_rng(2377+153*3+l)
    Z=rng.integers(1,P,(n,32),dtype=np.int32)
    Y=Z[:,:14].copy()
    Y[:,5:8]=Z[:,18:21]
    return Y,targets(Y,l)
def solve(j,d,make_basis=arrays):
    data=[];labels=0;primary=0
    for u in configs(j):
        B,X=make_basis(u,d)
        labels+=len(B);primary+=X.shape[1]
        if not X.shape[1]:continue
        K=reg(u,B,X)
        if K.shape[1]:
            A,V=expand(u,B,K);data.append((A,V))
    count=sum(V.shape[1]for A,V in data)
    Q=np.eye(count,dtype=np.int64)
    print('j,d',j,d,'monomials, TI, regular',labels,primary,count,flush=True)
    for l,n,s in [(3,49,3),(2,49,4)]:
        if not Q.shape[1]:break
        rng=np.random.default_rng(2377+15*j+d)
        Z,checks=pack(l,n)
        rows=[]
        for rep in range(s):
            Y=Z.copy();u=rng.integers(1,P,(14,),dtype=np.int32)
            Y[:,3:5]=u[:2];Y[:,8:12]=u[8:12];Y[:,12:14]=u[12:14]
            assert u[0]!=u[1]
            I=[]
            for A,V in data:
                W=np.zeros((3*n,len(V)),np.int32)
                lib.jet_rows(l,n,Y,len(V),A,W)
                I.append(W.astype(np.int64)@V%P)
            rows.append(np.column_stack(I))
        U=np.stack(rows).reshape(s,3,n,count)
        print('l',l,end=' ')
        for t,(I,M) in enumerate(checks):
            R=(U[:,t]-M@U[:,t,I,:]).reshape(s*n,count)%P
            Q=Q@null(R@Q%P)%P
            print(t-1,Q.shape[1],end=' ',flush=True)
        print(flush=True)
    return Q.shape[1]
if __name__=='__main__':
    failures=[]
    for j in range(3,8):
        for d in range(9,min(7+j,(25-j)//2)+1):
            a=solve(j,d)
            if a:failures.append((j,d,a))
    assert not failures,failures
    print('All mixed-sector kernels vanish.')
