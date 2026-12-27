"""T3 and T4 with two fixed hole jets in C,D coordinates. Keep the last
hole arbitrary, the high input a single coefficient, spectator positions free.
"""
from omegacut import *
def ipairs(t):
    return tuple(p for p in combinations(range(7),2) if sft(p)==t)
@cache
def pairpart(I,B):
    if len(I)!=len(B):return 0
    val=0
    for P in permutations(B):
        a=sg(P)
        for h,g in zip(I,P):
            if (h-g)%2 or g<h:
                a=0
                break
            a*=comb(g//2,(g-h)//2)
        val+=a
    return val
@cache
def Ypart(k,N,lam,degree_t):
    # y^L on Delta_{k-1}^2, ordinary rows N. Each y has an extra
    # factor (t-y)^2. Extract t^degree_t via the extra partition part.
    ans=defaultdict(int)
    extra=2*(k-1)-degree_t
    lp=tuple(sorted(lam+(extra,),reverse=True)) if extra else lam
    for u in sorted({a for target in CHANNELS[k] for a in target}):
        z=tcontact(k,u,N,lp)
        if z:ans[u]=z
    return dict(ans)
@cache
def fixed(k,I):
    # Returns {(A,lam,r,w): c}, r = combined x power consumed by the
    # t and free-hole shifts, w = t exponent supplied by north factors.
    h=hval(k);d=sft(I);M=compact(k+1)
    out=defaultdict(int)
    for extra in range(h+d-M+1):
        for A in monomial_basis(k+1,extra):
            for B in combinations(A,2):
                x=pairpart(I,B)
                if not x:continue
                H=tuple(y for y in A if y not in B)
                x*=sg(B+H);v=sft(B)-d
                for r in range(h+d-M-extra+1):
                    for w in range(2*(k-1)+1):
                        b=h+d-M-extra-r-2*(k-1)+w
                        if b<0:continue
                        for lam in parts(b,2*k-2,b):
                            y=Ypart(k,H,lam,w).get(v+r,0)
                            if y:out[A,lam,r,w]+=x*y
    return tidy(out)
@cache
def local(k,I,j,a):
    # a = index of the free label (C_i=2i+1, D_i=2i+2)
    out=defaultdict(int)
    for (A,lam,r,w),v in fixed(k,I).items():
        for p in range(r+1):
            # free-hole label increased by p, input for W increased by r-p-w
            out[k,A,lam,a+2*p,j+r-p-w]+=v*comb(a//2+p,p)*comb(j+r-p,r-p)
    return tidy(out)
def unknowns(t,a,j):
    d,b=dec(a)
    return [(I,j+t-s-p,row(d+p,r))
            for s in range(t,-2,-1) for I in ipairs(s)
            for p in range(t-s+1) for r in range(2)]
def matpart(unknown,kmax=4):
    B=defaultdict(dict)
    for i,(I,j,a) in enumerate(unknown):
        for k in range(3,kmax+1):
            for label,v in local(k,I,j,a).items():B[label][i]=v
    return np.array([[b.get(i,0) for i in range(len(unknown))] for b in B.values()],object)
def solve(t,i,j,kmax=4,verbose=0):
    X=unknowns(t,row(i,0),j)
    A=matpart(X,kmax)
    M=matrix(A)
    K=nullrows(M)
    if verbose:
        print('type',t,'i,j',i,j,'rows',len(A),'cols',len(X),'ker',len(K),flush=True)
        for v in K:print([(x,int(w)) for x,w in zip(X,v) if w])
    return X,K
if __name__=='__main__':
    for k in [3,4]:
        print('k',k,'ranks',[(i,len(fixed(k,i))) for t in (1,0,-1) for i in ipairs(t)],flush=True)
        for t in [-1,0,1]:solve(t,6,16,k,1 if t<1 or k==4 else 0)
