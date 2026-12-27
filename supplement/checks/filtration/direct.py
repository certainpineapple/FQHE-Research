"""Independent electron evaluations on configurations with any modest number of singletons.
Original e_i and U_i rows in every determinant, no transformed row formulas.
A dummy ordinate t for the particle acted on by the high CF is interpolated.
Both the electron wavefunction and its first partial derivative are evaluated modulo q.
"""
from spin import *
from joint import scale
from math import prod
from time import monotonic

def sign(order):
    return (-1)**sum(i>j for i,j in combinations(order,2))
@cache
def interpolation(P,q):
    M=nmod_mat([[pow(t,j,q) for j in range(P+1)] for t in range(P+1)],q)
    return np.array(M.inv().tolist(),np.int64)
def low(s,x):
    """literal A,B and first derivatives of the ordinary rows"""
    n=s.n;q=s.q;m=s.m;P=s.P
    x=int(x)
    def mono(k):return pow(x,k,q) if k>=0 else 0
    a=[mono(i) for i in range(m+1)]
    da=[i*mono(i-1) for i in range(m+1)]
    b=[0]*(m+1)
    db=[0]*(m+1)
    for i in range(m+3):
        c=-P*i*pow(m+2,-1,q)%q
        a.append(c*mono(i-1));da.append(c*(i-1)*mono(i-2))
        b.append(mono(i));db.append(i*mono(i-1))
    return np.array([a,b,da,db],np.int64)%q

@cache
def subsets(d,r):return tuple(combinations(range(d),r))
@cache
def wedgeidx(d,r):
    """indices for products of an exterior r-form with one more row"""
    U={t:i for i,t in enumerate(subsets(d,r))}
    V=subsets(d,r+1)
    A=np.array([[U[t[:i]+t[i+1:]] for i in range(r+1)] for t in V])
    B=np.array(V,np.int64)
    sg=np.array([(-1)**(r-i) for i in range(r+1)])
    return A,B,sg

def exterior(R,Rp,q):
    """Rows r x 2 x d. Return all 2^r choices of row types and all minors."""
    d=R.shape[2]
    E=np.ones((1,1),np.int64);Ep=np.zeros((1,1),np.int64)
    for r,(A,Ap) in enumerate(zip(R,Rp)):
        ix,c,sg=wedgeidx(d,r)
        F=(A[:,c]*sg).reshape(2,-1,len(sg))
        Fp=(Ap[:,c]*sg).reshape(2,-1,len(sg))
        E0=E[:,ix];Ep0=Ep[:,ix]
        E=(E0[None]*F[:,None]).sum(axis=-1).reshape(-1,len(ix))%q
        Ep=(Ep0[None]*F[:,None]+E0[None]*Fp[:,None]).sum(axis=-1).reshape(-1,len(ix))%q
    return E,Ep

@cache
def complement(d):
    U={t:i for i,t in enumerate(subsets(d,d-3))}
    tr=subsets(d,3)
    return np.array(tr,np.int64),np.array([U[tuple(i for i in range(d) if i not in t)] for t in tr]),\
           np.array([(-1)**(sum(t)-3) for t in tr])

def chart(s,w):
    """Eliminate all paired rows exactly, with pivots in the first k orbitals of each level."""
    q=s.q
    g=len(s.orbs);k=len(w)
    assert k<=s.m+1
    I=list(range(k))+list(range(s.m+1,s.m+1+k))
    J=[i for i in range(g) if i not in I]
    V=np.zeros((g,g-2*k),np.int64)
    V[J]=np.eye(g-2*k,dtype=np.int64)
    if k:
        pairs=[]
        for z in w:
            A,B,_,Bp=low(s,z)
            pairs.extend([(A+pow(2,-1,q)*Bp)%q,B])
        pairs=np.stack(pairs)
        M=matrix(pairs[:,I],q)
        V[I]=(-np.array(M.inv().tolist(),np.int64)@pairs[:,J])%q
        const=sign(I+J)*int(M.det())%q
    else:const=1
    return V,const

def allholes(V,H,q):
    d=V.shape[1]
    tr,ix,sg=complement(d)
    i,j,k=H.T
    M=V[i];R=V[j];N=V[k]
    out=np.zeros((len(H),len(tr)),np.int64)
    for z,(a,b,c) in enumerate(tr):
        out[:,ix[z]]=sg[z]*((R[:,b]*N[:,c]-R[:,c]*N[:,b])*M[:,a]
                         +(R[:,c]*N[:,a]-R[:,a]*N[:,c])*M[:,b]
                         +(R[:,a]*N[:,b]-R[:,b]*N[:,a])*M[:,c])
    return out%q

def numerators(s,w,z,derive):
    """M ordinary particles at w pairs and z singles.
    Return two (P+1, number of hole triples) arrays with powers of t and their derivatives in z[0].
    """
    w=list(map(int,w));z=list(map(int,z))
    q=s.q;P=s.P
    inv=lambda a:pow(int(a)%q,-1,q)
    T=np.arange(P+1,dtype=np.int64)
    b=len(z)
    assert 2*len(w)+b==s.N-1
    V,det=chart(s,w)
    H=allholes(V,np.array(s.H,np.int64),q)
    # Cross factors before the remaining first derivatives.
    f=det*pow(4,len(w),q)%q
    for x,y in combinations(w,2):f=f*pow(y-x,8,q)%q
    for x,y in combinations(z,2):f=f*pow(y-x,2,q)%q
    for x in w:
        for y in z:f=f*pow(y-x,4,q)%q
    D=np.full(P+1,f,np.int64)
    slopes=[]
    for x in w:D=D*((T-x)**2%q)%q*((T-x)**2%q)%q
    for y in z:
        D=D*((T-y)**2%q)%q
        slopes.append(np.array([2*inv(y-t)%q for t in T],np.int64))
    R=[];Rp=[]
    for i,x in enumerate(z):
        A,B,Ap,Bp=low(s,x)@V%q
        g=(sum(4*inv(x-y) for y in w)+sum(2*inv(x-y) for j,y in enumerate(z) if j!=i))%q
        if i==0:
            gp=-(sum(4*inv(x-y)**2 for y in w)+sum(2*inv(x-y)**2 for y in z[1:]))%q
            dD=(g+slopes[0])%q
        else:
            gp=2*inv(x-z[0])**2%q
            Ap=0*Ap;Bp=0*Bp
        R.append([(A+g*B)%q,B])
        Rp.append([(Ap+g*Bp+gp*B)%q,Bp])
    E,Ep=exterior(np.array(R),np.array(Rp),q)
    # Sum disjoint internal derivative pairs by the first occupied index.
    W=np.ones((P+1,1<<b),np.int64)
    Wp=np.zeros_like(W)
    for mask in range(1,1<<b):
        i=(mask&-mask).bit_length()-1
        left=mask^(1<<i)
        u=slopes[i]
        du=(-u*u*inv(2))%q if i==0 else 0
        U=u*W[:,left]
        Up=du*W[:,left]+u*Wp[:,left]
        for j in range(i+1,b):
            if (left>>j)&1:
                h=2*inv(z[i]-z[j])**2%q
                hp=-2*h*inv(z[i]-z[j])%q if i==0 else 0
                rem=left^(1<<j)
                U+=h*W[:,rem]
                Up+=h*Wp[:,rem]+hp*W[:,rem]
        W[:,mask]=U%q
        Wp[:,mask]=Up%q
    C=W@E%q
    Cp=(Wp@E+W@Ep+dD[:,None]*C)%q
    P0=(interpolation(P,q)@(D[:,None]*C%q))%q
    P1=(interpolation(P,q)@(D[:,None]*Cp%q))%q
    return P0@H.T%q,P1@H.T%q if derive else None

@cache
def orthweight(P,m,l,k,j,q):
    """Coefficient via the spinor with l antiholomorphic factors (finite factorial formula).
    Divide by binomial(m+2l,k) to make the highest derivative coefficient 1.
    """
    d=k-l
    if not 0<=j+d<=P+m:return 0
    v=sum((-1)**i*comb(l,i)*comb(m+l,k-i)*
            fall(P-j+m+l-k+i,i)*fall(j+k-i,l-i)
            for i in range(max(0,k-m-l),min(k,l)+1))
    w=v*pow(comb(m+2*l,k),-1,q)%q
    a=cfweight(P,m,l,k,j)
    assert w==a.numerator*pow(a.denominator,-1,q)%q
    return w

def direct(s,w,x):
    """Coefficient at ordered pairs w, followed by distinct singleton coordinates x."""
    q=s.q
    w=list(map(int,w));x=list(map(int,x))
    assert min(w+x)>s.P and len(set(w+x))==len(w+x) and max(w+x)<q
    act=np.zeros((s.size,),np.int64)
    groups={}
    for d,(ids,pos,C) in s.blocks.items():
        levels=np.array([s.joints[i] for i in pos])
        val,b=np.unique(levels,return_index=True)
        weights=np.array([[orthweight(s.P,s.m,int(l),d+int(l),j,q) for j in range(s.P+1)] for l in val],np.int64)
        groups[d]=ids,pos,C,list(zip(b,list(b[1:])+[len(levels)])),weights
    for i,v in enumerate(w+x):
        pair=i<len(w)
        if pair:
            a,ap=numerators(s,w[:i]+w[i+1:],[v]+x,True)
        else:
            k=i-len(w)
            a,ap=numerators(s,w,x[:k]+x[k+1:],False)
        powv=np.array([pow(v,j,q) for j in range(s.F+1)],np.int64)
        for d,(ids,pos,C,ranges,weights) in groups.items():
            j0=max(0,-d);j1=min(s.P,s.F-d)+1
            if j1<=j0:continue
            pw=powv[j0+d:j1+d]
            A=a[j0:j1,ids]
            if pair:
                A=(ap[j0:j1,ids]-(np.arange(j0+d,j1+d)*pow(v,-1,q)%q)[:,None]*A)%q
            else:
                if k%2:A=-A
            vals=weights[:,j0:j1]@((pw[:,None]*A)%q)%q
            for a0,(u,b) in enumerate(ranges):
                act[pos[u:b]]+=C[u:b]@vals[a0]
    return act%q

def check(s,count=2):
    from pair import Pair,prodcols
    from joint import p
    q=s.q
    rng=np.random.default_rng(98437)
    coords=np.array([rng.choice(q-s.P-100,s.n+1,replace=False)+s.P+2 for j in range(count)])
    X=Pair(s).calc(coords[:,:-2],coords[:,-2],coords[:,-1])
    for w,a in zip(coords,X):
        g=list(map(int,w[:-2]))
        D=prod(y-x for x,y in combinations(g,2))
        k=len(g)
        scale=pow(4*(s.P-(s.m+2)*pow(2,-1,q)),k,q)*pow(D,10,q)%q
        scale=scale*(-1)**(k*(k-1)//2+k*(s.m+2-k))%q
        # conversion from (f,g) ordered basis to (e,U), determinant:
        # f_{m+1} supplies B_{m+2}=-1. First m+1 A-U coefficients are
        # kappa(1-(i+1)/(m+2)); after fixing B they equal kappa.
        basis=(-1)**(s.m+3)*pow((s.P-(s.m+2)*pow(2,-1,q))%q,s.m+1,q)%q
        b=direct(s,g,w[-2:])
        bad=np.flatnonzero((a*scale-b*basis)%q)
        ratios={int(u*pow(int(v),-1,q)%q)for u,v in zip(a,b) if int(v)}
        if len(bad):
            print('observed scale',ratios,'expected',basis*pow(scale,-1,q)%q,flush=True)
        assert not len(bad)
        assert not ((direct(s,[v+1 for v in g],w[-2:]+1)-b)%q).any()
    print('match',s.describe(),flush=True)
if __name__=='__main__':
    from joint import p
    for n,L in [(4,0),(4,2),(6,2),(8,0),(8,4)]:check(Spin(n,L,p))
