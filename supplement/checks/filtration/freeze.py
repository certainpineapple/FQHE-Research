"""Freeze all but M electrons by ordinary pairs at infinity. 
Minimal north power q_M-(2*e-M) in the tensor f wedge H. 
m'=M/2-1, P'=P-(n-M/2)/2. Work at a fixed high input/output power.
"""
from edge import *
@cache
def orb(M,h):
    # return d of local E repr.
    return (h-1)//2 if h<M+1 else M//2
def PP2(M,n):return 7*n-4+M//2
def localdeg(M,e):
    # q= d_N+2n-e-((N-M)F-d_{N-M}): if M even, remainder r.
    r=M//2
    return 5*r*r-2*r-e
@cache
def inputsF(M,e):
    P=2*(M-1)
    Q=localdeg(M,e)
    ret=[]
    for H in combinations(range(M+2),3):
        R=tuple(h for h in range(M+2) if h not in H)
        d=sum(orb(M,h) for h in R)
        for j in range(P+1):
            u=Q-((M-1)*(M-2)+d+P-j)
            if u>=0:ret.append((u,R,j))
    return ret,{a:b for b,a in enumerate(ret)}
def flat(M,R):
    if M+1 not in R:return ((R,1,0),)
    assert R[-1]==M+1
    return ((R[:-1]+(M+2,),1,0),(R,-1,1))
@cache
def expansion(R,j):
    if j<0 or j>2*len(R):return {}
    rr=tuple(map(ordrow,R)); A=defaultdict(int)
    # M_D: (z-t)^2 -> z^2-2zt+t^2.
    for lam in parts(2*len(R)-j,2,len(R)):
        scalar=(-2)**lam.count(1)
        for mask,z in multiply(rr,lam).items():
            H=tuple(i for i in range(mask.bit_length()) if mask>>i &1)
            A[H]+=scalar*z
    return tidy(A)

def unroll(M,n,u,R,j):
    S=defaultdict(int)
    p=PP2(M,n)
    for T,a,b in flat(M,R):
        for Y,z in expansion(T,j).items():S[u,Y]+=a*z*(p if b else 2)
    return tidy(S)
@cache
def matrixA(M,e,k,n):
    W,_=inputsF(M,e)
    out={}
    for idx,(u,R,j) in enumerate(W):
        if not any(u in q for q in CHANNELS[k]):continue
        for (_,Y),y in unroll(M,n,u,R,j).items():
            for mask,z in contact(k,u,Y).items():
                if mask not in out:out[mask]=defaultdict(int)
                out[mask][idx]+=z*y
    return tuple(r for row in out.values() if (r:=tidy(row)))

def arrows(M,e,n):
    # dual of d/dz from weight e to weight e+1.
    out=defaultdict(lambda:defaultdict(int))
    src,_=inputsF(M,e);_,dst=inputsF(M,e+1)
    p=PP2(M,n)
    for i,(u,R,j) in enumerate(src):
        if u:out[dst[u-1,R,j]][i]+=2*u
        if j<2*(M-1):out[dst[u,R,j+1]][i]-=2*(j+1)
        for h,k in enumerate(R):
            terms=[(k-2,2*(k//2))] if k<M+1 else [(k-1,M+2),(k-2,-(M//2)*p)]
            for z,b in terms:
                if b and z not in R:
                    S=R[:h]+(z,)+R[h+1:]
                    out[dst[u,tuple(sorted(S)),j]][i]+=b*sg(S)
    return dict(out)
def pullback(idx,T):
    R=defaultdict(int)
    for i,z in T.items():
        if i not in idx:continue
        for j,y in idx[i].items():R[j]+=y*z
    return tidy(R)
def freeze2(M,e,n):
    # Pull back one pair at infinity, no division by the common (nonzero) factor. 
    # Restriction of the ordinary 3-hole tensor to the new subspace.
    assert M>=6
    small=M-2
    W,idx=inputsF(M,e)
    new,_=inputsF(small,e)
    out={}
    # map by evaluating hole hodge contraction at the last filled row combination of E_{m'-1}
    # incl. the d=m' row with U=-kappa B.
    L=PP2(small,n)
    for i,(u,R,j) in enumerate(new):
        H=tuple(z for z in range(small+2) if z not in R)
        if small+1 in H:opts=[(H,-L),(H[:-1]+(small+2,),2)]
        else:opts=[(H,2)]
        data={}
        for A,b in opts:
            S=tuple(z for z in range(M+2) if z not in A)
            # Hodge sign h to h for complement. 
            data[idx[u,S,j]]=b*sg(H+R)*sg(A+S)
        out[i]=data
    return out
def readleaf(M,e,n,v):
    if M>4:
        return pullback(freeze2(M,e,n), readleaf(M-2,e,n,v))
    W,_=inputsF(4,e)
    out={}
    for i,(u,R,j) in enumerate(W):
        z=sum(read4(a,Y,v)*b for (a,Y),b in unroll(4,n,u,R,j).items())
        if z:out[i]=z
    return out
def fullread(M,e,n):
    jmax=min(11-e,2*(n-e))
    test=[]
    ans=defaultdict(int)
    for j in range(jmax+1):
        v=HWv(n-e,e-4,j)
        Q=readleaf(M,e+j,n,v)
        for h in range(j-1,-1,-1):Q=pullback(arrows(M,e+h,n),Q)
        test.append(Q)
        num=(-1)**j * 2**(jmax-j)*fall(2*(n-e),jmax)//fall(2*(n-e),j)
        for i,c in Q.items():ans[i]+=num*c
    return tidy(ans),test
def contactsF(M,e,n,kmin=3,kmax=6,debug=False):
    top=localdeg(M,e)-refdeg(M-1)
    for j in range(top+1):
        arr=[arrows(M,e+h,n) for h in range(j-1,-1,-1)]
        if debug:print(' t-step',j,flush=True)
        for k in range(kmin,min(M,kmax)+1):
            for r in matrixA(M,e+j,k,n):
                for d in arr:r=pullback(d,r)
                if r:yield r
def testF(M,e,n=43,q=65521,kmax=6):
    t=monotonic()
    Q,terms=fullread(M,e,n)
    W,_=inputsF(M,e)
    a=Elim(q)
    b=a.inc(contactsF(M,e,n,3,kmax))
    c=Elim(q);c.pivots=a.pivots.copy()
    out=[]
    for z in terms:
        d=Elim(q);d.pivots=a.pivots.copy()
        out.append(int(d.add(z)))
    print('M e n',M,e,n,'inputs',len(W),'rank',b,'null',len(W)-b,'read +',int(c.add(Q)),'separate',out,'time',round(monotonic()-t,1),flush=True)
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    if args:testF(*args)
    else:
        for M in [4,6]:
            for e in (10,8,6,4):
                testF(M,e)
