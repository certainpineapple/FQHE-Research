"""Sufficient null relations on the southern formal tensor with one second derivative."""
from duowitness import *
def append2(label,d,j):
    f,z=label
    if j==2:
        assert f is None
        return ((d,j),z),(-1)**z.bit_count()
    m,v=appendrow(z,lab(d,j))
    return (f,m),v
def ords(S):return tuple((d,1-j,j) for d,j in map(decode,S))
@lru_cache(maxsize=10000)
def mul2(S,dt,L):
    if dt is None:return {(None,m):v for m,v in multiply(ords(S),L).items()}
    out=defaultdict(int)
    for a in set(L)|({0} if len(S)>=len(L) else set()):
        K=list(L)
        if a:K.remove(a)
        A=multiply(ords(S),tuple(K))
        for h,v in enumerate((a*(a-1),2*a,1)):
            if not v:continue
            for m,z in A.items():
                key,t=append2((None,m),dt+a,h)
                if t:out[key]+=v*z*t*(-1)**len(S)
    return tidy(out)
def dyadic(M,E):
    # (marked shift, ordinary exterior basis)
    for S in monomial_basis(M,E):yield None,S
    for d in range(-2,compact(M)+E-compact(M-1)+1):
        for S in monomial_basis(M-1,compact(M)+E-compact(M-1)-d):yield d,S
def delta2(M,E):
    for b in (0,1):
        v=compact(M)+E-(M-2)+b-compact(M-1)
        for t in range(v+compact(M-1)-compact(M-2)+2,-1,-1):
            for dt,S in dyadic(M-1,v-t):
                if b and dt is not None:continue
                R=defaultdict(int)
                for k in range(M):
                    a=M-1-k
                    w=(-2*a,1) if not b else (-2*a*(a-1),-a,1)
                    for label,z in mul2(S,dt,(1,)*k).items():
                        for j,c in enumerate(w):
                            if not c:continue
                            key,y=append2(label,t+a-1-b,j)
                            if y:R[key]+=c*y*(-1)**(M-1+k)*z
                if R:yield tidy(R)
def diffeo(M,E):
    for a in range(E+2):
        for S in monomial_basis(M,E+1-a):
            R=defaultdict(int)
            for i,h in enumerate(S):
                d,j=decode(h)
                Z=bmask(S)^(1<<h)
                for y,t in ([(1,1)] if j==0 else [(1,a),(2,1)]):
                    if not t:continue
                    key,v=append2((None,Z),d+a-1,y)
                    if v:R[key]+=t*v*(-1)**(M-1-i)
            if a:
                for b in range((a-1)//2+1):
                    y=-2*(comb(M,2) if a==1 else (M-1 if b==0 else 1))
                    if not y:continue
                    L=tuple(i for i in (a-1-b,b) if i)
                    if len(L)>M:continue
                    for label,v in mul2(S,None,L).items():R[label]+=y*v
            if R:yield tidy(R)
def sufficient(T,M,E,size,q,verbose=True,extra=()):
    cols={}
    def name(key):
        if key not in cols:cols[key]=len(cols)
        return cols[key]
    for k in T:name(k)
    R=list(delta2(M,E))+list(diffeo(M,E))+list(extra)
    for eq in R:
        for k in eq:name(k)
    A=np.zeros((len(R),len(cols)),np.int64 if q else object)
    Y=np.zeros((len(cols),size),A.dtype)
    for j,row in enumerate(R):
        for k,v in row.items():A[j,name(k)]=v%q if q else v
    for k,v in T.items():Y[name(k)]=v
    if A.shape[0]:
        U=matrix(A,q)
        if q:B,r=U.rref();den=1
        else:B,den,r=U.rref()
        X=Y*int(den)
        pivot=[]
        for row in B.tolist()[:r]:
            a=next(i for i,z in enumerate(row) if z)
            pivot.append(a)
            for j,z in enumerate(row):
                if z and a!=j:X[j]-=int(z)*Y[a]
        X=np.delete(X,pivot,axis=0)
        if q:X%=q
    else:X=Y;r=0
    if verbose:print('  rels',len(R),'r',r,'south',len(Y),'to',len(X),flush=True)
    return X
def joint2(n,L,top=2,q=65521,exact=0,write=0):
    t=monotonic()
    R,xy=probes(n,L,q)
    lh=tuple((i,j) for i in range(2,top+1) for j in range(i,top+1))
    s=Duo(n,L,q,lh)
    a=Duo(n,L,None,lh) if exact else s
    if exact:
        for lab,W in a.chain.items():s.chain[lab][:]=np.array(W%q,np.int64)
        for lab,C in a.pairs.items():
            for k,v in C.items():s.pairs[lab][k]=v%q
    s.show()
    f=Electronic(s)
    P=np.array([f.eval(w,x) for w,x in xy])
    T=[];rr=[]
    for k in CHANNELS:
        Y=sector2(a,k)
        A=sufficient(Y,2*n-k,excess(n,L,k),a.size,a.q)
        T.append(A)
        clear2()
        U=np.vstack(T)
        X=np.array(U%q,np.int64)
        K=nullrows(matrix(X,q),q)
        V=K@P.T%q
        z=matrix(np.vstack([V,R]),q).rank()
        rr.append(s.size-len(K))
        print(' k',k,'rank',rr[-1],'duo',matrix(V,q).rank(),'both',z,'of',len(xy),
               't',round(monotonic()-t,2),flush=True)
    if exact:
        assert matrix(U).rank()==rr[-1]
    if write:
        record={'n':n,'L':L,'layers':lh,'q':q,'ranks':rr,'rT_Q_checked':bool(exact),'ninput':a.size,
           'single':matrix(R,q).rank(),'duo':matrix(V,q).rank(),'both':z,'target':len(xy),'probes':xy}
        Path('cert',f'joint_{n}_{L}_{top}.json').write_text(json.dumps(record,indent=1),encoding='utf8')
    return a,U,R,P
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    if args:joint2(*args)
    else:
        for n,L in sorted(E):
            if (n,L)!=(4,2):joint2(n,L)
