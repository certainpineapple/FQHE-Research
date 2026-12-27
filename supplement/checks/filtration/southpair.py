"""Exact paired probes for an antisymmetric first-order exterior tensor, with
at most one 2nd derivative. Used after a northern contact. Interpolation needs
only T3 and T4 in the spectator coordinates. No falling-angular truncation.
"""
from duokernel import *
import random
def resdegree(M,E,k):
    b=M-2*k
    return refdeg(M)+E-k-10*comb(k,2)-4*k*b-3*comb(b,2)
def powerpart(size,n,top=None):
    if top is None:top=size
    if not n:
        if not size:yield ()
        return
    for a in range(min(top,size),-1,-1):
        if a*n<size:break
        for T in powerpart(size-a,n-1,a):yield (a,)+T
def monlabels(g,k,b):
    return [(u,v) for i in range(g+1) for u in parts(i,k,i) for v in parts(g-i,b,g-i)]
def elementary(z):
    u=[1]
    for x in z:u=[1]+[b+x*a for a,b in zip(u,u[1:])]+[x*u[-1]]
    return u
@cache
def points(M,E,k,prime=65521):
    b=M-2*k;g=resdegree(M,E,k)
    terms=monlabels(g,k,b)
    if not terms:return []
    rng=random.Random((M+E)*749+k)
    mat=[];out=[]
    while len(out)<len(terms):
        n=2*len(terms)-len(out)+10
        P=[];vals=[]
        for i in range(n):
            X=rng.sample(list(range(1,M-k+12)),M-k)
            w=tuple(sorted(X[:k]));z=tuple(sorted(X[k:]))
            A=elementary(w);B=elementary(z)
            vals.append([(prod(A[j] for j in u)*prod(B[t] for t in v))%prime for u,v in terms])
            P.append((w,z))
        G,h=nmod_mat(mat+vals,prime).transpose().rref()
        pivot=[next(i for i,x in enumerate(row) if x) for row in G.tolist()[:h]]
        R=mat+vals;S=out+P
        mat=[R[i] for i in pivot];out=[S[i] for i in pivot]
    return out
@cache
def unpack(mask):
    return tuple(i for i in range(mask.bit_length()) if mask>>i&1)
@cache
def shortpowers(maxh,x):
    # monomial values up to the largest required label
    p=[x**j for j in range(maxh+3)]
    return [tuple(p[d+j]*fall(d+j,r)//(x**r) if d+j>=r else 0
           for r in (0,1)) for d,j in map(decode,range(maxh))]
class Formula:
    def __init__(self,N,w,z,maxh):
        self.n=N;self.w=w;self.z=z
        self.L=L=lcm(*(abs(i-j) for i,j in combinations(w+z,2)))
        self.u={};self.up={};self.H={};self.Hp={}
        for i in w+z:
            self.u[i]=sum((4 if j in w else 2)*(L//(i-j)) for j in w+z if j!=i)
            self.up[i]=-sum((4 if j in w else 2)*(L//(i-j))**2 for j in w+z if j!=i)
            for j in z:
                if j==i:continue
                self.H[i,j]=2*(L//(i-j))**2
                self.Hp[i,j]=-4*(L//(i-j))**3
        self.wcol={}
        self.zcol={}
        self.special={}
        for v in w+z:
            mon=shortpowers(maxh,v)
            A=[0 if not i%2 else t[0] for i,t in enumerate(mon)]
            B=[t[0] if not i%2 else 0 for i,t in enumerate(mon)]
            Ap=[0 if not i%2 else t[1] for i,t in enumerate(mon)]
            Bp=[t[1] if not i%2 else 0 for i,t in enumerate(mon)]
            if v in w:
                self.wcol[v]=([4*a+2*b for a,b in zip(A,Bp)],B)
                self.special[v]=(A,B,Ap,Bp)
            else:
                self.zcol[v]=([L*a+self.u[v]*b for a,b in zip(A,B)],B)
        @cache
        def hf(Y):
            if not Y:return 1
            i=Y[0]
            return sum(self.H[i,j]*hf(Y[1:r]+Y[r+1:]) for r,j in enumerate(Y[1:],1))
        self.hf=hf
        self.terms={}
        self.det_cache={}
    def cols(self,site):
        if site in self.terms:return self.terms[site]
        w=self.w;z=self.z;L=self.L
        Q=tuple(a for v in w if v!=site for a in self.wcol[v])
        Z=tuple(v for v in z if v!=site)
        terms=[]
        for mask in range(1<<len(Z)):
            T=tuple(v for a,v in enumerate(Z) if (mask>>a)&1)
            C=tuple(self.zcol[v][(mask>>i)&1] for i,v in enumerate(Z))
            b0=self.hf(T)
            if site is None:
                if b0:terms.append((Q+C,b0))
                continue
            a=site
            u=self.u[site]
            r0=1 if site in z else -4
            r1=1 if site in z else 10
            b1=u*b0;b2=(r0*u**2+r1*self.up[a])*b0
            for i,x in enumerate(T):
                h=self.hf(T[:i]+T[i+1:])
                b1+=self.H[a,x]*h
                b2+=(2*r0*u*self.H[a,x]+r1*self.Hp[a,x])*h
                for j,y in enumerate(T[i+1:],i+1):
                    b2+=2*r0*self.H[a,x]*self.H[a,y]*self.hf(T[:i]+T[i+1:j]+T[j+1:])
            if site in z:
                if b2:terms.append((Q+C,L*b2*(-1)**z.index(site)))
            else:
                # ordinary partner column, with coefficients of f and f' kept separately
                A,B,Ap,Bp=self.special[site]
                aa=-8*b1*L;cc=2*b0*L*L;dd=-2*b1*L
                W=[aa*a+b2*b+cc*c+dd*d for a,b,c,d in zip(A,B,Ap,Bp)]
                R=[-cc*a-dd*b for a,b in zip(A,B)]
                terms.append((Q+C,W,R))
        self.terms[site]=terms
        return terms
    def coef(self,key):
        mark,mask=key
        n=self.n
        ids=unpack(mask)
        def det(cols):
            if not cols:return 1
            return int(fmpz_mat([[c[i] for i in ids] for c in cols]).det())
        if mark is None:
            return self.L**2*sum(v*det(cols) for cols,v in self.cols(None))
        d,j=mark;assert j==2
        t=0
        for a in self.z:
            f=a**(d+2)
            t+=f*sum(v*det(cols) for cols,v in self.cols(a))
        for a in self.w:
            f=a**(d+2);fp=(d+2)*f//a
            for cols,C,R in self.cols(a):
                last=[f*C[i]+fp*R[i] for i in ids]
                t+=((-1)**(n-2))*int(fmpz_mat([[c[i] for i in ids] for c in cols]+[last]).det())
        return t
def amplitudes(T,M,E,s,debug=False,q=None):
    labels=list(T)
    if not labels:return np.zeros((0,s),np.int64 if q else object)
    n=max(key[1].bit_length() for key in labels)
    t=monotonic()
    A=[]
    for k in range(M//2,-1,-1):
        pts=points(M,E,k)
        if not pts:continue
        for w,z in pts:
            J=Formula(M,w,z,n)
            A.append([(J.coef(key)%q if q else J.coef(key)) for key in labels])
        if debug:print('  south M E k',M,E,k,'tests',len(pts),'time',round(monotonic()-t,2),flush=True)
    if not A:return np.zeros((0,s),np.int64 if q else object)
    W=np.array(list(T.values()))
    if q:return np.array(A,np.int64)@W%q
    return np.array((fmpz_mat(A)*matrix(W)).tolist(),object)
def selfcheck(M,E):
    # Check exact known null relations on paired probes.
    terms=list(delta2(M,E))+list(diffeo(M,E))
    if not terms:return
    order=tuple(set(k for v in terms for k in v))
    n=max(k[1].bit_length() for k in order)
    for k in range(M//2+1):
        w=tuple(range(1,k+1));z=tuple(range(k+1,M-k+1))
        D=Formula(M,w,z,n)
        V={key:D.coef(key) for key in order}
        for i,R in enumerate(terms):
            h=sum(V[j]*a for j,a in R.items())
            assert not h,(M,E,k,i,h,R)
    print('checked',M,E,len(terms),flush=True)
def test(n,L,exact=0,q=65521,top=2,r0=5):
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
    f=Electronic(s);P=np.array([f.eval(w,x) for w,x in xy])
    T=[];rr=[]
    for k in CHANNELS:
        Y=sector2(a,k)
        M=2*n-k;e=excess(n,L,k)
        if k>=r0:A=amplitudes(Y,M,e,a.size,True,a.q)
        else:A=sufficient(Y,M,e,a.size,a.q)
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
        record={'n':n,'L':L,'layers':lh,'q':q,'ranks':rr,'rT_Q_checked':bool(exact),'ninput':a.size,
           'single':matrix(R,q).rank(),'duo':matrix(V,q).rank(),'both':z,'target':len(xy),'probes':xy}
        Path('cert',f'south_{n}_{L}_{top}.json').write_text(json.dumps(record,indent=1),encoding='utf8')
    return a,U,R,P
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    if args:test(*args)
    else:
        for m,e in [(2,0),(3,1),(4,2),(5,0),(6,2),(7,1),(8,2)]:selfcheck(m,e)
