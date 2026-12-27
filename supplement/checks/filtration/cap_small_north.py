"""Lower cutoff at e=4 for n=10,11. Add an exact allowance for the kernel of
the southern projection at all contact sizes. Boundary test on the actual low labels."""
from capang import *
from capfield import allg
from stencil import Slab,Stream,nullbasis,polys,compact,monomial_basis,excess,nmod_mat
import json
from pathlib import Path
def boundary(n):
    r=Poly(n,4)
    X,ix=cone(n,4,0)
    L=np.array([r.low(j,[(h%2,h//2) for h in H]) for H,j in X if j<2 or j==2 and 1 in H],object)
    M=build(n)
    G=M[-3]
    A=M[-2]
    T=M[-1]
    g=(5*n-1)*(n-3)*comb(6*n-7,n-5)
    P=4*n-2
    f=Qfrac(fac(n)*fac(P),fac(n+3)*fac(P-n+5)*fac(n-3))
    h=Qfrac(n-3,3*n+4)
    D=np.array(prim([(v*g+f*(a-t*h))*(f.denominator*h.denominator) for v,a,t in zip(G,A,T)]),object)
    w=[]
    for Z in (L,np.vstack([L,D]),np.vstack([L,G,A])):
        w.append([matrix(Z[:,:24]).rank(),matrix(Z).rank()])
    print('boundary',w,'low',len(L),flush=True)
    return w
@cache
def basis(n,k):
    S=2*n-k;M=n-1+2*k
    E=excess(n,n-4,k)
    r=M+3-S;v=E+compact(S)-compact(S-1)-(S-2)
    return tuple((u,Y) for u in range(r+1) for Y in monomial_basis(S-1,v-u))
def delta(n,q,W,a,k):
    S=len(W);b=S-a;F=5*n-3
    Z=[pow(int(x),-1,q) for x in W]
    def vand(z):
        return prod(int(v)-int(u) for u,v in combinations(z,2))%q
    ha=n+1-a;hb=n+1-b
    factor=prod(pow(int(w),n+2*k,q) for w in W)%q
    factor=factor*pow(vand(W[:a])*vand(W[a:])%q,-1,q)%q
    if (a*(ha+hb)+b*hb)%2:factor=-factor
    out=[]
    @cache
    def ordinary(h):
        d,t=dec(h)
        R=[]
        for j,z in enumerate(Z):
            c=(-(d+1) if t else 1)*pow(z,d,q)%q
            R.append((c if j>=a else ((F+2)*t*pow(z,d+1,q)+z*c))%q)
        return R
    @cache
    def marked(u):
        R=[]
        for j,z in enumerate(Z):
            B=prod(z-r for r in Z if r!=z)%q
            D=sum(pow(z-r,-1,q) for r in Z if r!=z)%q
            C=-(3*D+u*pow(z,-1,q))%q
            if j<a:C=F+2+z*C
            R.append(C*B*pow(z,u,q)%q)
        return R
    for u,Y in basis(n,k):
        V=[marked(u)]+[ordinary(h) for h in Y]
        out.append(int(nmod_mat(V,q).det())*factor%q)
    return out
def test(n,cut=None,kmax=5,q=251,seed=124):
    if cut is None:cut=n-5
    from time import monotonic
    t=monotonic()
    angles=boundary(n)
    Y,X,D=allg(n,4)
    top=(5*n-1)*(n-3)*Y[D.index(('f',0,n-1))]+Y[D.index((0,n,1))]-Y[D.index((1,n,1))]
    ids=np.array([i for i,(H,j) in enumerate(X) if 2<=j<=cut])
    size=len(ids)
    print('n',n,'K',cut,'cols',size,flush=True)
    W=Slab(n,4,q,kmax)
    rng=np.random.default_rng(seed+n)
    V=np.eye(size,dtype=np.int64)
    hist=[];counts=defaultdict(int)
    for k in range(3,kmax+1):
        d=len(basis(n,k))
        hd=V.shape[1]
        R=Stream(hd+d,q)
        ha0=list(range(k+3));ha0.sort(key=lambda h:abs(h*2-k-2))
        while ha0:
            new=[]
            for ha in ha0:
                a=n+1-ha
                count=24 if k<5 else 12
                z=np.array([rng.choice(q-1,2*n-k,replace=False)+1 for _ in range(count)],np.int64)
                AB=polys(z[:,:a],q),polys(z[:,a:],q)
                DD=np.array([delta(n,q,T,a,k) for T in z],np.int64)
                F=W.rows(k,ha,count,rng,AB)
                if k<=4:assert not ((F@(top%q))%q).any()
                B=F[:,ids]
                if k>3:B=B@V%q
                gain=R.add(np.column_stack([B,DD]))
                counts[k,ha]+=count
                if gain>=2:new.append(ha)
            ha0=new
        K=nullbasis(R).astype(np.int64)[:hd]
        eig=matrix(K,q).rank()
        print(k,hd,'delta',d,'rank',R.rank,'free',R.N-R.rank,'proj',eig,'t',round(monotonic()-t,1),flush=True)
        hist.append([k,hd,d,R.rank,R.N-R.rank,eig])
        V=V@K%q
        if eig<=11 or (eig<=12 and n!=10):break
    low=np.array([i for i,(H,j) in enumerate(X) if j<2])
    G=matrix(np.column_stack((W.G[:,low],W.G[:,ids]@V%q)),q).rank()
    RR=np.vstack((W.G,W.R))
    rg=matrix(np.column_stack((RR[:,low],RR[:,ids]@V%q)),q).rank()
    print('added HW rank',G,'final bound',len(low)+V.shape[1]-G,'explicit',len(low)+11-23,'R',rg,flush=True)
    rec=dict(n=n,K=cut,mod=q,seed=seed,ncols=size,nlow=len(low),ranks=hist,boundary=angles,G=G,GR=rg,counts={str(i):v for i,v in counts.items()})
    Path('cert',f'top_small_{n}_{cut}.json').write_text(json.dumps(rec,indent=1),encoding='utf8')
    return rec
if __name__=='__main__':
    if len(sys.argv)>1:test(*map(int,sys.argv[1:]))
    else:
        for n in [10,11]:test(n)
