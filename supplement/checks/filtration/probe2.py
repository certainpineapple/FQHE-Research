"""Streaming tests with lowest-weight relations at the compact end."""
from rankblock import Stream
from freezeprobe import *
from freeze import orb,tidy,flat
from itertools import product
from collections import defaultdict
def lowers(M,e,n,q=251):
    # coefficient convention of inputsF is the ordered occupied exterior product
    _,idx=inputsF(M,e)
    r=M//2;P=4*n-2;m=n-1;F=5*n-3
    p0=(PP2(M,n)-1)*pow(2,-1,q)%q
    def unchanged(t):
        if t<M-1:return [(t,1)]
        return [(M,1),(M-1,-p0)]
    def raised(t):
        if t==M-1:return [(M+1,n-r+1)]
        d,b=decode(t)
        if b:return [(t+2,m+1-d),(t+1,-P)]
        return [(t+2,m-d)]
    for H in combinations(range(M),3):
        for j in range(2*M-2):
            u=j-e+2+sum(orb(M-2,h) for h in H)
            if u<0:continue
            row=defaultdict(int)
            def plus(u0,j0,coef,move):
                if coef%q==0:return
                fo=[raised(h) if i==move else unchanged(h) for i,h in enumerate(H)]
                for c in product(*fo):
                    K=tuple(i for i,b in c)
                    if len(set(K))<3:continue
                    R=tuple(i for i in range(M+2) if i not in K)
                    row[idx[u0,R,j0]]+=sg(K+R)*coef*prod(b for i,b in c)
            if u:plus(u-1,j,F-u+1,-1)
            plus(u,j+1,-(P-j),-1)
            for a in range(3):plus(u,j,-1,a)
            yield tidy(row)
def addrows(S,rows):
    Y=np.zeros((128,S.N),np.int64);i=0
    for row in rows:
        for j,c in row.items():Y[i,j]=c%S.q
        i+=1
        if i==len(Y):
            S.add(Y)
            i=0;Y.fill(0)
    if i:S.add(Y[:i])
def proberows(M,e,n,k,perha,q,rng):
    # round-robin by the number of unfilled u-vector positions
    for z in range(0,perha,32):
        rem=min(32,perha-z)
        yield np.vstack([sampleF(M,n,e,k,ha,rem,q,rng) for ha in haall(M,k)])
def streamcheck(M,e,n=43,perha=160,q=251,kmax=5,low=1,seed=275):
    W=qfread(M,e,n,q)
    rng=np.random.default_rng(seed)
    t=monotonic()
    S=Stream(W.shape[1],q)
    print('stream M e n',M,e,n,'size',S.N,flush=True)
    if low:
        addrows(S,lowers(M,e,n,q))
        print(' lower',S.rank,'null',S.N-S.rank,'time',round(monotonic()-t,2),flush=True)
    for k in range(3,min(kmax,M)+1):
        c=perha if k<5 else (perha//4 if k==5 else max(5,perha//20))
        repeats=0
        for Y in proberows(M,e,n,k,c,q,rng):
            if S.add(Y):
                repeats=0
            else:
                repeats+=1
                if repeats>=2:break
            if S.rank==S.N:break
        b=S.adds(W)
        print(' k',k,'processed',S.processed,'rank',S.rank,'null',S.N-S.rank,'read +',b,'time',round(monotonic()-t,2),flush=True)
        if not b[0]:break
    return S,W
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    if args:streamcheck(*args)
    else:
        for M in [6,8,10]:
            for e in (10,8,6,4):
                if M==10 and e==10:continue
                streamcheck(M,e,43,400,251,5)
