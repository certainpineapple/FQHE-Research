"""Large-j contact shape on two tied holes and a variable hole."""
from reduced import *
from omegacut import dec
pairs=tuple(I for I in combinations(range(7),2) if shiftc(I)<=1 and 6 not in I or (6 in I and shiftc(I)<=1))
# In right coordinates list of low indices 0=U0 1=V0 2=U1 3=V1 4=U2 5=V2 7=V3
low=(0,1,2,3,4,5,7)
pairs=tuple(sorted((I for I in combinations(low,2) if shiftc(I)<=1),key=lambda I:-shiftc(I)))
def uv(d,b):return 2*d+3*b
def Tuv(h,F,q):
    # Return C,D dual labels as function of weights on U,V columns.
    d,b=divmod(h,2);d-=b
    if d<0:return [(0,1)]
    r=pow(F+2,-1,q)
    return [(2*d+1,r),(2*d+2,((F+1-d) if b else -(d+1))*r%q)]
def change(X,K,F,q):
    Y=defaultdict(lambda:np.zeros(K.shape[1],np.int64))
    for (H,j),v in zip(X,K):
        if not v.any():continue
        for U in product(*[Tuv(h,F,q) for h in H]):
            J=tuple(h for h,c in U)
            if len(set(J))<3:continue
            Y[tuple(sorted(J)),j]+=(sg(J)*prod(c for h,c in U)%q)*v
    V=sorted(Y)
    return V,np.array([Y[k]%q for k in V],np.int64)
def rank0(A,q):
    if min(A.shape)==0:return np.zeros((0,A.shape[1]),np.int64)
    M,a=matrix(A,q).rref()
    return np.array(M.tolist()[:a],np.int64).reshape(-1,A.shape[1])
def free(n=15,e=6,k=4,q=251,kind=1):
    K=looseK(n,e,k,q)
    X=high(n,e)
    U,G=fix(n,e,K,q)
    ix=[i for i,(H,j) in enumerate(X) if U[i].any() and j>=3]
    V=[X[i] for i in ix]
    U=rank0(U[ix].T,q).T
    if kind:V,U=change(V,U,5*n-3,q)
    s=np.array([max(dec(h)[0] if kind else h//2-h%2 for h in H) for H,j in V])
    return V,U,s
def gens(n=15,e=6,k=4,q=251,i=6,length=1,kind=1,show=1):
    X,U,s=free(n,e,k,q,kind)
    M=(s<i)|(s>i+length)
    Q=nullrows(matrix(U[M],q),q)
    A=rank0(Q@U.T%q,q)
    def nm(H):return name(H) if not kind else ''.join('CD'[dec(h)[1]]+str(dec(h)[0]) for h in H)
    if show:
        for v in A:
            print([(nm(X[t][0]),(int(v[t])+q//2)%q-q//2) for t in np.flatnonzero(v)])
    return X,A
def canon(n=15,e=6,k=4,q=251,kind=1,idx=6,debug=True):
    X,U,s=free(n,e,k,q,kind)
    d=lambda h:dec(h)[0] if kind else h//2-h%2
    def avoid(t):
        H,j=X[t]
        # Use a separated last hole. Low pairs by shifts.
        b=sorted(H,key=d)
        return (-sum(d(l) for l in b[:2]), d(b[2]),b)
    ix=sorted(range(len(X)),key=avoid)
    A=rank0(U[ix].T,q)
    P=np.argmax(A!=0,axis=1)
    def nm(H):
        return name(H) if not kind else ''.join('CD'[dec(h)[1]]+str(dec(h)[0]) for h in H)
    if debug:
        print(Counter(nm(sorted(X[ix[j]][0],key=d)[:2]) for j in P))
        for j,v in zip(P,A):
            if s[ix[j]]!=idx:continue
            print([(nm(X[ix[t]][0]),(int(v[t])+q//2)%q-q//2) for t in np.flatnonzero(v)[:25]],'count',len(np.flatnonzero(v)))
    return [X[t] for t in ix],P,A
if __name__=='__main__':canon(*map(int,sys.argv[1:]))
