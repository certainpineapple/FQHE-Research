"""Pair-sampling proof for southern zero with prior 3/4-cluster tests."""
from southjoint import *
from edge import shift, splitR
@cache
def monoprofile(k,mark,A):
    # mark=(d,2), ordinary entries A. A k=3 or 4 contact.
    P=tuple([mark]+[decode(t) for t in A])
    out={}
    for goal,w in CHANNELS[k].items():
        left=sum(goal)-k*(k-1)-sum(d for d,j in P)
        if left<0:continue
        for lam in parts(left,2*k,left):
            z=0
            for g in permutations(goal):
                b=[i-d for i,(d,j) in zip(g,P)]
                if min(b)<0:continue
                v=prod(fall(y,j) for y,(d,j) in zip(b,P))
                if v:z+=sg(g)*v*northcoeff(tuple(sorted(b)),lam)
            if z:out[lam]=w*z
    return out
@cache
def subterm(k,mark,mask):
    ids=unpack(mask);R=defaultdict(int)
    if mark is None:return {}
    for A,B,s in splitR(ids,k-1):
        for lam,v in monoprofile(k,mark,A).items():
            if len(lam)>len(B):continue
            d=2*(k-1)
            # Here all k contact slots are part of the same Delta_M^2.
            d=2*k
            Q=(d,)*(len(B)-len(lam))+tuple(d-a for a in reversed(lam))
            for y,c in multiply(ords(B),Q).items():R[y]+=s*c*v
    return tidy(R)
def derivative(T,q):
    U=defaultdict(lambda:np.zeros_like(next(iter(T.values()))))
    for (mark,mask),v in T.items():
        if mark is None:continue
        d,j=mark
        if d+j:U[(d-1,j),mask]+=v*(d+j)
        for a in unpack(mask):
            if a>=2 and not ((mask>>(a-2))&1):
                sg0=1-2*((mask>>(a-1))&1)
                U[mark,mask^(1<<a)^(1<<(a-2))]+=sg0*(a//2)*v
    for i,x in U.items():
        if q:x%=q
        else:
            # divided-power scaling handled by caller
            pass
    return {a:x for a,x in U.items() if x.any()}
def subtests(T,M,size,q,lo=3):
    R=[]
    while T:
        for k in range(lo,min(4,M)+1):
            G=defaultdict(lambda:np.zeros_like(next(iter(T.values()))))
            for key,x in T.items():
                for y,c in subterm(k,*key).items():G[y]+=x*(c%q if q else c)
            if q:R.extend([(x%q) for x in G.values() if (x%q).any()])
            else:R.extend([x for x in G.values() if x.any()])
        T=derivative(T,q)
    return np.array(R,dtype=np.int64 if q else object).reshape(-1,size)
def testall(n,L,exact=0,q=65521):
    t=monotonic()
    R,xy=probes(n,L,q)
    s=Duo(n,L,q)
    a=Duo(n,L,None) if exact else s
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
        M=2*n-k;e=excess(n,L,k)
        if k<=4:
            S=subtests(Y,M,a.size,a.q,k)
            T.append(S)
            print('  prior 3-4',len(S),'time',round(monotonic()-t,2),flush=True)
        A=amplitudes(Y,M,e,a.size,True,a.q)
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
        record={'n':n,'L':L,'layers':a.lh,'q':q,'ranks':rr,'rT_Q_checked':bool(exact),'ninput':a.size,
           'single':matrix(R,q).rank(),'duo':matrix(V,q).rank(),'both':z,'target':len(xy),'probes':xy}
        Path('cert',f'sub_{n}_{L}.json').write_text(json.dumps(record,indent=1),encoding='utf8')
    return a,U,R,P
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    if args:testall(*args)
    else:
        for n,L in sorted(E):
            if n>4:testall(n,L)
