"""T3,T4 at bounded marked moments without free slots. Work at minimal
corrected shift, so all the extra spectator columns can only keep leading terms."""
from omegacut import *
from itertools import product
@cache
def tn(k,j,nu,N,lam):
    T=0
    for target,w in CHANNELS[k].items():
        for s,u in enumerate(target):
            if u<nu:continue
            v=j+u-nu
            for Y in permutations(target[:s]+target[s+1:]):
                b=tuple(y-dec(h)[0] for y,h in zip(Y,N))
                if min(b)<0:continue
                mu=prod(z for z,h in zip(b,N) if not h%2)
                if mu:T+=(-1)**s*sg(Y)*w*mu*comb(v,j)*northcoeff(tuple(sorted((v,)+b)),lam)
    return T
@cache
def Llocal(k,A,j):
    out=defaultdict(int)
    t=sft(A)
    h=hval(k)-2*(k-1)
    for B,c in trans(A,max(max(q) for q in CHANNELS[k])).items():
        nu=t-sft(B)
        for N in combinations(B,k-1):
            w=h+j-sft(N)-nu
            if w<0:continue
            S=tuple(i for i in B if i not in N)
            a=sg((*N,*S))*c
            for lam in parts(w,2*k,len(S)):
                m=tn(k,j,nu,N,lam)
                if m:
                    for Y,d in neg(S,lam).items():out[Y]+=a*d*m
    return tidy(out)
def case(X,kmax=3,show=False):
    D=defaultdict(dict)
    for j0,(A,j) in enumerate(X):
        for k in range(3,kmax+1):
            for Y,v in Llocal(k,A,j).items():D[k,Y][j0]=v
    M=np.array([[v.get(i,0) for i in range(len(X))] for v in D.values()],object).reshape(-1,len(X))
    R=matrix(M)
    if show:print('num',len(X),'rows',len(D),'r',R.rank(),'null',nullrows(R).tolist(),flush=True)
    return R,D
def val(h):
    if h==0:return 11
    if h in (1,2):return 7
    return 5
def run(r,kmax=3):
    t=monotonic()
    A=tuple(range(2*r+3))
    print('r',r,kmax,flush=True)
    for j in range(5,1,-1):
        R,D=case([(A,j)],kmax)
        print(' full j',j,'r',R.rank(),'#',len(D),flush=True)
    for d in range(max(r+5,10),0,-1):
        X=[(tuple(x for x in A if x!=h),d-dec(h)[0]) for h in A if 2<=d-dec(h)[0]<=val(h)]
        if not X:continue
        R,T=case(X,kmax)
        print(' one d',d,'dim',len(X),'r',R.rank(),'rows',len(T),'t',round(monotonic()-t,2),flush=True)
        if R.rank()<len(X):print('  holes j',[(next(a for a in A if a not in q),b) for q,b in X],'ker',nullrows(R).tolist()[:3],flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
