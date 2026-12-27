"""Two excited CFs. Couple the excited pair, then couple to the four ordinary holes.
Basis row and column normalizations agree with penalty.py.
"""
from penalty import *
from math import prod
def integral2(A,q=None):
    if q:
        return [int(v.numerator)*pow(int(v.denominator),-1,q)%q for v in A]
    dx=lcm(*[int(v.denominator) for v in A])
    return [int(v*dx) for v in A]
@cache
def cg(m,l,h,j,r):
    """Coefficient of the normalized power r in (y-x)^j times the polarized pair."""
    u=m+2*l-j;v=m+2*h-j
    if not 0<=r<=u+v:return ()
    Z=defaultdict(int)
    for a in range(max(0,r-v),min(u,r)+1):
        x=comb(u,a)*comb(v,r-a)
        for b in range(j+1):
            i=a+b;k=j+r-i
            if h==l and k<=i:continue
            Z[i,k]+=(-1 if b%2 else 1)*comb(j,b)*x
    return tuple((i,k,Q(y,comb(u+v,r))) for (i,k),y in Z.items() if y)
class Duo:
    def __init__(self,n,L,q=None,lh=((2,2),)):
        self.n=n;self.L=L;self.N=N=2*n
        self.m=m=n-1;self.P=2*(N-1);self.F=m+self.P
        self.q=q;self.dtype=np.int64 if q else object
        self.orbs=o=tuple((l,i) for l in (0,1) for i in range(m+2*l+1))
        self.H=H=tuple(combinations(range(len(o)),4))
        self.ix=ix={t:i for i,t in enumerate(H)}
        self.shifts=ds=np.array([sum(o[h][1]-o[h][0] for h in I)-m-L for I in H])
        self.rr={d:np.flatnonzero(ds==d).tolist() for d in range(int(ds.min()),int(ds.max())+1)}
        self.lh=lh
        self.moves=mv={}
        for d,ids in self.rr.items():
            nxt=self.rr.get(d+1,())
            lookup={H[i]:j for j,i in enumerate(nxt)}
            A=np.zeros((len(ids),len(nxt)),self.dtype)
            for a,v in enumerate(ids):
                for k,h in enumerate(H[v]):
                    l,i=o[h]
                    if i==m+2*l or h+1 in H[v]:continue
                    y=H[v][:k]+(h+1,)+H[v][k+1:]
                    A[a,lookup[y]]=i+1
            mv[d]=A
        self.size=0
        self.mult={}
        self.chain={}
        self.pairs={}
        self.info=[]
        self.track={}
        for l,h in lh:
            assert 2<=l<=h
            for j in range(int(l==h),m+2*l+1,1+int(l==h)):
                e=l+h-j;M=2*m+2*e
                if -e not in mv:continue
                A=np.eye(len(self.rr[-e]),dtype=self.dtype)
                steps=[];co={}
                for r in range(M+1):
                    d=r-e
                    if d not in mv:
                        assert not A.shape[1]
                        break
                    steps.append((d,A))
                    for i,k,v in cg(m,l,h,j,r):co[(l,i),(h,k)]=v
                    A=A@mv[d]
                    if q:A=A*pow(r+1,-1,q)%q
                    else:A=A//(r+1)
                if A.shape[1]:
                    basis=nullrows(matrix(A.T,q),q)
                else:basis=np.eye(len(self.rr[-e]),dtype=self.dtype)
                b=len(basis)
                assert b==len(self.rr[-e])-A.shape[1]
                if not b:continue
                lab=(l,h,j)
                self.mult[lab]=b
                self.track[lab]=slice(self.size,self.size+b)
                self.size+=b;self.info.extend([lab]*b)
                W=np.zeros((b,len(H)),self.dtype)
                for d,A in steps:
                    T=basis@A
                    W[:,self.rr[d]]=T%q if q else T
                self.chain[lab]=W
                self.pairs[lab]=dict(zip(co,integral2(list(co.values()),q)))
        self.cmap=defaultdict(list)
        for lab,ar in self.pairs.items():
            for occ,a in ar.items():
                self.cmap[occ].append((self.track[lab],a,self.chain[lab]))
        self.match=defaultdict(list)
        for occ in self.cmap:
            self.match[sum(i-l for l,i in occ)].append(occ)
    def check(self):
        # highest weight in the uncoupled determinant coordinates
        for lab,W in self.chain.items():
            for a in self.pairs[lab]:
                (l,i),(h,k)=a;d=i-l+k-h
                ix=self.rr[d]
                c=self.pairs[lab][a]
                U=0
                for b,z in [(((l,i+1),(h,k)),i+1),(((l,i),(h,k+1)),k+1)]:
                    U+=z*self.pairs[lab].get(b,0)
                A=c*(W[:,ix]@self.moves[d])-U*W[:,self.rr.get(d+1,())]
                if self.q:A%=self.q
                assert not A.any(),(lab,a)
    def show(self):
        print('Duo n L',self.n,self.L,'inputs',self.size,'mult',self.mult,flush=True)
    def update(self,X,i,occ,w):
        for key,y,C in self.cmap[occ]:
            v=C[:,i]*y
            if self.q:v%=self.q
            X[key]+=v*w
@cache
def weight2(P,m,row,j):
    l,i=row
    if l==0:return 1
    if l==1:return j*(m+2)-P*i
    return hweight(P,m,l,i-l,((j,1),))
# North evaluation, k slots in a fixed order (one or two higher orbitals first).
@lru_cache(maxsize=50000)
def combo2(k,P,m,R):
    # symmetric collection of exponent targets on Delta^2
    val=defaultdict(int)
    for target,z in CHANNELS[k].items():
        def rec(rank,left,inputs,scale):
            if rank==k:
                val[tuple(sorted(inputs))]+=scale
                return
            l,i=R[rank]
            for j,t in enumerate(left):
                x=t-i+l
                if x<0 or x>P:continue
                v=weight2(P,m,(l,i),x)
                if v:rec(rank+1,left[:j]+left[j+1:],inputs+(x,),scale*(1-2*(j%2))*v)
        rec(0,target,(),z)
    return tuple(tidy(val).items())
def contact2(k,P,m,R,lam):
    return sum(v*northcoeff(Z,lam) for Z,v in combo2(k,P,m,R))
@cache
def mark2(P,m,row,a):
    # Invert the southern coordinates. Right-compose by z^a, then expand in
    # the basis z^{d+j} partial^j, j=0..level, using finite differences.
    l,i=row
    d=m-i+l+a
    Y=[]
    u=m+2*l-i
    for j in range(l+1):
        z=sum((-1)**(j-b)*comb(j,b)*weight2(P,m,(l,u),a+b) for b in range(j+1))
        z*=(-1)**l
        assert z%fac(j)==0
        if z:Y.append(((d,j),z//fac(j)))
    return tuple(Y)
@lru_cache(maxsize=9000)
def southern2(P,m,S,f,lam):
    if f is None:return {(None,mask):v for mask,v in outs(P,m,S,lam).items()}
    T=defaultdict(int)
    for a in set(lam)|({0} if len(S)>=len(lam) else set()):
        L=list(lam)
        if a:L.remove(a)
        Z=outs(P,m,S,tuple(L))
        for (d,j),coef in mark2(P,m,f,a):
            assert d+j>=0
            if j>=2:
                for mask,t in Z.items():T[(d,j),mask]+=t*coef
            else:
                v=lab(d,j)
                for mask,t in Z.items():
                    if (mask>>v)&1:continue
                    T[None,mask|(1<<v)]+=t*coef*(-1)**((mask% (1<<v)).bit_count())
    return tidy(T)
def choices(s,M,bound):
    o=s.orbs
    ps=[s.m-i+l for l,i in o]
    J=tuple(sorted(range(len(o)),key=lambda i:ps[i]))
    def rec(r,j,z,rows):
        if not r:
            Y=tuple(sorted(rows))
            yield Y,tuple(i for i in range(len(o)) if i not in rows),z
            return
        for a in range(j,len(J)-r+1):
            if sum(ps[i] for i in J[a:a+r])>z:break
            yield from rec(r-1,a+1,z-ps[J[a]],rows+(J[a],))
    yield from rec(M,0,bound,())
def normalpair(a,b):return tuple(sorted((a,b)))
def inner_terms(s,k,other,f):
    # For a fixed set of occupied ordinary positions in the south plus f (possibly None),
    # enumerate compatible labelled holes and northern rows.
    for H in combinations(other,4):
        index=s.ix[H]
        d=s.shifts[index]
        pairs=s.match.get(d,())
        if not pairs:continue
        R=tuple(i for i in other if i not in H)
        a=sg(H+R+tuple(i for i in range(len(s.orbs)) if i not in other))
        north=tuple(s.orbs[i] for i in R)
        for pair in pairs:
            if f is None:yield index,pair,pair+north,a
            elif pair[1]==f:yield index,pair,(pair[0],)+north,a*(-1)**(k-1)
            elif pair[0]==f:yield index,pair,(pair[1],)+north,a*(-1)**k
def sector2(s,k,debug=True):
    N=s.N;M=N-k;P=s.P;m=s.m;q=s.q
    e=excess(s.n,s.L,k)
    t=monotonic()
    o=s.orbs
    T=defaultdict(lambda:np.zeros(s.size,s.dtype))
    # At least one high orbital enters the northern contact.
    fset=[None]+sorted({x for pair in s.cmap for x in pair})
    nG=0;nI=0
    for f in fset:
        D=compact(M)+e-(m-f[1]+f[0] if f else 0)
        nrest=M-int(f is not None)
        if D<compact(nrest):continue
        for I,other,h in choices(s,nrest,D):
            S=tuple(o[i] for i in I)
            ZZ=tuple(inner_terms(s,k,other,f))
            if not ZZ:continue
            for lam in parts(h,2*k,M):
                U=southern2(P,m,S,f,lam)
                if not U:continue
                nG+=1
                X=np.zeros(s.size,s.dtype)
                for i,pair,R,a in ZZ:
                    nI+=1
                    c=contact2(k,P,m,R,lam)
                    if c:s.update(X,i,pair,(a*c)%q if q else a*c)
                if q:X%=q
                if not X.any():continue
                for label,v in U.items():
                    T[label]+=X*(v%q if q else v)
        if q:
            for X in T.values():X%=q
    if debug:print(' k',k,'excess',e,'terms',nG,nI,'rows',len(T),'t',round(monotonic()-t,2),flush=True)
    return T
def clear2():
    clear();southern2.cache_clear();combo2.cache_clear()
def screen(n,L,q=65521,kmax=6,lmax=2):
    s=Duo(n,L,q,lh=tuple((l,h) for l in range(2,lmax+1) for h in range(l,lmax+1)))
    s.show();s.check()
    A=[]
    for k in range(3,kmax+1):
        T=sector2(s,k)
        if T:A+=list(T.values())
        clear2()
        if A:print(' formal rank',matrix(np.array(A,s.dtype),q).rank(),'of',s.size,flush=True)
    return s,A
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    if args:screen(*args)
    else:
        for v in [(4,0),(5,1),(5,2),(6,0),(6,1),(6,2),(7,1)]:screen(*v)
