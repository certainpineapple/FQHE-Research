"""Formal local probes. One free coordinate and M-1 ordinary first-order rows.
No cut on angular momentum in the local/formal computations.
"""
from local4 import *
from math import prod
@cache
def vertices(M,e):
    t=tuple((u,R) for u in range(e+1) for R in monomial_basis(M-1,e-u))
    return t,{a:i for i,a in enumerate(t)}
def loweronce(M,e):
    if e<1:return []
    S,_=vertices(M,e); _,lookup=vertices(M,e-1)
    def op():
        for i,(u,R) in enumerate(S):
            if u:yield i,lookup[u-1,R],u
            for j,h in enumerate(R):
                b=h//2
                if not b or h-2 in R:continue
                F=R[:j]+(h-2,)+R[j+1:]
                yield i,lookup[u,tuple(sorted(F))],b*sg(F)
    return list(op())
@cache
def northC(k,u,A):
    ds=list(map(decode,A))
    t=sum(next(iter(CHANNELS[k])))-u-(k-1)*(k-2)-sum(t[0] for t in ds)
    if t<0:return ()
    val=defaultdict(int)
    for q,w in CHANNELS[k].items():
        if u not in q:continue
        i=q.index(u);P=q[:i]+q[i+1:]
        for C in permutations(P):
            b=tuple(y-d for y,(d,t1) in zip(C,ds))
            if min(b)<0:continue
            c=prod(t for t,(_,a) in zip(b,ds) if a)*sg(C)*(-1)**i*w
            if c:val[tuple(sorted(b))]+=c
    return tuple((lam,v) for lam in parts(t,2*(k-1),t) if
                 (v:=sum(c*northcoeff(b,lam) for b,c in val.items())))
@lru_cache(maxsize=100000)
def restC(S,lam):
    if len(lam)>len(S):return ()
    R=tuple((d,1-a,a) for d,a in map(decode,S))
    return tuple(multiply(R,lam).items())
def splitR(R,h):
    for A in combinations(R,h):
        B=tuple(i for i in R if i not in A)
        yield A,B,sg(A+B)

@lru_cache(maxsize=100000)
def contact(k,u,R):
    J=len(R)+1-k
    if not any(u in q for q in CHANNELS[k]):return {}
    H=defaultdict(int)
    for A,B,s in splitR(R,k-1):
        for lam,v in northC(k,u,A):
            if len(lam)>J:continue
            d=2*(k-1)
            exponents=(d,)*(J-len(lam))+tuple(d-a for a in reversed(lam))
            for mask,y in restC(B,exponents):
                H[mask]+=s*v*y
    return tidy(H)
def contactraw(M,e,k,q=None):
    S,_=vertices(M,e)
    h={}
    for i,(u,R) in enumerate(S):
        for mask,y in contact(k,u,R).items():
            if mask not in h:h[mask]=np.zeros(len(S),np.int64 if q else object)
            h[mask][i]=y if not q else y%q
    return np.array(list(h.values()),np.int64 if q else object).reshape(-1,len(S))
def pull(M,e,A,q=None):
    n=len(vertices(M,e)[0])
    if e==0 or len(A)==0:return np.empty((0,n),dtype=np.int64 if q else object)
    B=np.zeros((len(A),n),dtype=np.int64 if q else object)
    for i,j,b in loweronce(M,e):
        B[:,i]+=b*A[:,j]
    return B%q if q else B
def pseq(M,e,kmax=6,q=None):
    A=[]
    for t in range(e+1):
        B=pull(M,t,A,q)
        R=[contactraw(M,t,k,q) for k in range(3,min(kmax,M)+1)]
        A=np.vstack([B]+R)
        yield t,A

def evalpair(h):
    d,b=decode(h)
    return (d+1,1) if b else (2,0)
@cache
def put(source,target):
    d,k=decode(source);i,b=decode(target)
    j=i-d
    if j<0:return 0
    if b==k:return j+1
    if b>k:return 0
    return -4*comb(j+1,2)
@cache
def map3(A,R):
    return sum(prod(put(x,y) for x,y in zip(A,S))*sg(S) for S in permutations(R))
@cache
def read6base(u,R,q):
    W=defaultdict(int)
    for A,(i,j),sgn in splitR(R,3):
        a,b=evalpair(i);c,d=evalpair(j)
        v=(a*d-b*c)*sgn
        if not v:continue
        for j,z in enumerate(inputs(q)):
            h,B=z
            if h<u:continue
            x=v*comb(h-u+5,5)*map3(A,B)
            if x:W[j]+=x
    return tidy(W)
def read6v(e,q,v):
    K=[read(*z,v) for z in inputs(q)]
    return [sum(K[i]*a for i,a in read6base(u,R,q).items()) for u,R in vertices(6,e)[0]]
def rankplus(A,U,q=None,base=None):
    r=matrix(A,q).rank() if base is None else base
    R=np.vstack([A,np.array(U,dtype=A.dtype)])
    V=matrix(R%q if q else R,q).rank()
    return V-r
def main6(emax=8,q=65521):
    M=6
    t=monotonic()
    for e,A in pseq(M,emax,6,q):
        N=A.shape[1]
        r=matrix(A,q).rank()
        print('e',e,'q0',refdeg(M-1)+e,'N,r',N,r,'+ d=0?;',end=' ',flush=True)
        for l in range(6,-1,-2):
            d=refdeg(M-1)+e-23-(12-l)
            if d>0:continue
            U=[read6v(e,12-l,v) for v in diag_sym(l,l)]
            print('l',l,'d',d,'adds',rankplus(A,U,q,r),end=' | ',flush=True)
        print('t',round(monotonic()-t,1),flush=True)
if __name__=='__main__':
    main6(int(sys.argv[1]) if len(sys.argv)>1 else 8)
