"""Dimension comparison after angular-independent T3, T4 screens.
For n=12..14 explicitly append the entire inverted delta slack in T4.
All modular ranks are lower bounds; no modular upper bound is used.
"""
from rankblock import Stream
from angular import *
import json
from math import prod
@cache
def delta_basis(n,e=6):
    S=2*n-4;M=n+7
    E=excess(n,n-e,4)
    r=M+3-S;v=E+compact(S)-compact(S-1)-(S-2)
    return tuple((u,Y) for u in range(r+1) for Y in monomial_basis(S-1,v-u))
def deltam(n,q,W,a,e=6):
    S=len(W);b=S-a;F=5*n-3
    Z=[pow(int(x),-1,q) for x in W]
    def vand(z):
        return prod(int(v)-int(u) for u,v in combinations(z,2))%q
    ha=n+1-a;hb=n+1-b
    factor=prod(pow(int(w),n+8,q) for w in W)%q
    factor=factor*pow(vand(W[:a])*vand(W[a:])%q,-1,q)%q
    if (a*(ha+hb)+b*hb)%2:factor=-factor
    out=[]
    @cache
    def ordinary(h):
        d,t=dec(h)
        R=[]
        for j,z in enumerate(Z):
            c=(-(d+1) if t else 1)*pow(z,d,q)%q
            # North U is south V and north V is south U. Right coordinates multiplied by F+2.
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
    for u,Y in delta_basis(n,e):
        V=[marked(u)]+[ordinary(h) for h in Y]
        out.append(int(nmod_mat(V,q).det())*factor%q)
    return out
def polys(z,q):
    w=np.zeros((len(z),z.shape[1]+1),np.int64)
    w[:,0]=1
    for t in z.T:
        w=np.roll(w,1,axis=1)-w*t[:,None]
        w%=q
    return w
def nodes(n,ha,k,q,count,rng,e=6):
    S=2*n-k;a=n+1-ha
    z=np.array([rng.choice(q-1,S,replace=False)+1 for i in range(count)],np.int64)
    A=polys(z[:,:a],q);B=polys(z[:,a:],q)
    U=np.array([deltam(n,q,T,a,e) for T in z],np.int64)
    return (A,B),U
def allowed(H,j,n):
    if j>=6 and not any(h in (0,1,3) for h in H):return False
    if j>=8 and 1 not in H and sum(h in (0,1,2,3,5) for h in H)<2:return False
    if j>=12 and sum(h in (0,1,2,3,4,5,7) for h in H)<2:return False
    return True
def opmat(n,X,q):
    ix={v:i for i,v in enumerate(X)}
    out=[]
    for t in (0,1):
        for i in range(-1,n+1):
            for b in range(int(i<0 or i==n),2):
                V=frm(t,i,b,n)
                if any(c and j>=2 and (H,j) not in ix for (H,j),c in V.items()):continue
                y=np.zeros(len(X),np.int64)
                for v,c in V.items():
                    if v in ix:y[ix[v]]=c%q
                out.append(y)
    for i,(H,j) in enumerate(X):
        if j==2 and 1 in H:
            y=np.zeros(len(X),np.int64);y[i]=1
            out.append(y)
    for typ in (0,1):
        V=np.zeros((n,len(X)),np.int64)
        legal=np.ones(n,bool)
        S=2*n-7+typ
        for H,j in high(n):
            if sum(h%2 for h in H)!=typ+1:continue
            K=tuple(sorted(H,key=lambda y:y%2!=typ))
            a,b,c=[t//2 for t in K]
            for g in range(a,b):
                d=(S+2*g-3*(a+b-1+c))*sg(K)
                if (H,j) in ix:V[g,ix[H,j]]=d%q
                elif d:legal[g]=False
        out.extend(V[legal])
    return np.array(out)
def test(n=12,cut=0,q=251,seed=3467,cert=0):
    t=monotonic()
    J=cone(n,6,0)[0]
    ids=np.array([i for i,(H,j) in enumerate(J) if j>=2 and (not cut or allowed(H,j,n))])
    X=[J[i] for i in ids]
    K=opmat(n,X,q)
    rK=matrix(K,q).rank()
    W=Slab(n,6,q,4)
    R=Stream(len(X),q)
    rng=np.random.default_rng(seed+n)
    delta=len(delta_basis(n))
    print('n',n,'raw',len(J),'working',len(X),'K',rK,'delta',delta,'t',round(monotonic()-t,2),flush=True)
    counts=defaultdict(int)
    for k in (3,4):
        if k==4:
            U=nullbasis(R).astype(np.int64)
            B=Stream(U.shape[1]+delta,q)
            SS=Stream(U.shape[1],q)
            DD=Stream(max(1,delta),q)
        else:B=R
        hs=list(range(k+3))
        hs.sort(key=lambda a:abs(2*a-k-2))
        while hs:
            nxt=[]
            for ha in hs:
                N=32
                if k==4 and delta:
                    ab,D=nodes(n,ha,k,q,N,rng)
                else:ab=None
                F=W.rows(k,ha,N,rng,ab)[:,ids]
                assert not ((F@K.T)%q).any(),('construction',n,k,ha)
                if k==4:
                    F=F@U%q
                    SS.add(F)
                    if delta:
                        DD.add(D)
                        F=np.column_stack((F,D))
                gain=B.add(F)
                counts[k,ha]+=N
                if gain>=2:nxt.append(ha)
            hs=nxt
        print(' k',k,'rank',B.rank,'free',B.N-B.rank,'need',rK,'t',round(monotonic()-t,2),flush=True)
    print(' separate T4',SS.rank,'delta',DD.rank,'both',B.rank,'intersection',SS.rank+DD.rank-B.rank,flush=True)
    nG=0;qb=0
    if n==12 and not cut:
        from apoly import Poly
        qb=matrix(Poly(n).matrix()[:,:-1]).rank()
        lo=[i for i,(H,j) in enumerate(J) if j<=1]
        kernel=nullbasis(B).astype(np.int64)
        Y=(U@kernel[:U.shape[1]])%q
        nG=matrix(np.column_stack([W.G[:,lo],W.G[:,ids]@Y%q]),q).rank()
        print(' extra angular rank',nG,'on explicit at most',qb,flush=True)
    data={'n':n,'prime':q,'seed':seed,'raw':len(J),'cut':cut,'columns_kept':len(X),'n_delta':delta,'rank_explicit':rK,
          'rank_three':R.rank,'additional_rows_rank':B.rank,'free':B.N-B.rank,'counts':{str(k):int(v) for k,v in counts.items()}}
    if cert:
        assert B.N-B.rank-nG==rK-qb
        data.update({'angular_additional':nG,'angular_rank_bound':qb})
        Path('cert',f'stencil_{n}.json').write_text(json.dumps(data,indent=1),encoding='utf8')
    return data
if __name__=='__main__':test(*map(int,sys.argv[1:]))
