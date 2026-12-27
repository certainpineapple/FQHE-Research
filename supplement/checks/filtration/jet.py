"""Triangular north jets of the lowest marked tensor. c_nu(u,H,j)=coefficient in J_+^nu alpha.
r=nu+u. At j=0 and nu=0, free xi_H. At arbitrary u the lowest equation determines c0.
Use the coefficient derivative recurrence to generate higher jets.
"""
from rankblock import *
from fast import *
from edge import drow, shift, wt, vholes, leaf, HWv, tidy
from bands import nullbasis
from collections import defaultdict
class Jet:
    def __init__(self,n,e=6,q=251,exact=False):
        self.n=n;self.e=e;self.q=q
        self.F=5*n-3;self.P=4*n-2
        self.L=n-e
        self.r=-1
        self.d=0
        self.fx={}
        self.R=np.empty((0,0),np.float64)
        self.a={};self.t=monotonic()
        self.exact=exact
    def next(self):
        self.r+=1
        r=self.r;d0=self.d;e=self.e;q=self.q;n=self.n
        smax=e+r-1
        assert smax<n
        old=vholes(smax-1)
        orb=vholes(smax)
        ix={H:i for i,H in enumerate(orb)}
        fresh=len(orb)-len(old)
        self.d+=fresh
        zero=np.zeros((len(orb),self.d))
        b=zero.copy()
        b[len(old):,d0:]=np.eye(fresh)
        if r:
            b[:len(old),:d0]=self.fx[r-1,0]*(self.F-r+1)
        for i in range(len(old)-1,-1,-1):
            H=old[i];j=smax-shift(H)
            for k,h in enumerate(H):
                d,c=decode(h)
                terms=[(h+2,n-1+c-d)]
                if c:terms.append((h+1,-self.P))
                for a,t in terms:
                    if a in H:continue
                    K=H[:k]+(a,)+H[k+1:]
                    b[i]-=sg(K)*t*b[ix[tuple(sorted(K))]]
            b[i]=(b[i]*pow(self.P-j+1,-1,q))%q
        self.fx[r,0]=b
        for nu in range(1,r+1):
            u=r-nu
            p=self.fx[r-1,nu-1]
            b=self.fx[r,nu-1]*(u+1)
            for i,H in enumerate(orb):
                # Add the input and ordinary hole derivative in the previous shell.
                j=smax-shift(H)
                g=b[i,:d0]
                if j:g-=j*p[i]
                for t,h in enumerate(H):
                    if h>=2 and h-2 not in H:
                        K=H[:t]+(h-2,)+H[t+1:]
                        g-=sg(K)*(h//2)*p[ix[tuple(sorted(K))]]
            self.fx[r,nu]=b%q
        self.R=np.pad(self.R,((0,0),(0,fresh)))
        self.a[r]=(orb,ix)
        return fresh
    def read(self):
        D=self.e-4
        q=self.q
        if self.r!=7-D:return
        R=[]
        for a in range(8-D):
            v=HWv(self.L,D,a)
            y=leaf(self.e+a,v,7*self.n-2)
            z=np.zeros(self.d)
            for (u,H),w in y.items():
                x=self.fx[a+u,a][self.a[a+u][1][H]]
                z[:len(x)]+=int(w%q)*x
            R.append(z%q)
        A=np.array([(-1)**a*(fall(2*self.L,len(R)-1)//fall(2*self.L,a))%q for a in range(len(R))])
        self.R=np.vstack([A@np.array(R),*R])%q
    def active(self,k):
        qs=powers_used(k)
        nu=self.r-max(qs)
        if nu<0:return None
        req=[]
        mats=[]
        h=self.e+nu-1
        for u in qs:
            Hs=self.a[u+nu][0]
            j=[h+u-shift(H) for H in Hs]
            B=self.fx[u+nu,nu]
            req+= [(*H,u,i) for H,i in zip(Hs,j)]
            mats.append(np.pad(B,((0,0),(0,self.d-B.shape[1]))))
        return np.array(req,np.int64),np.vstack(mats)
    def shrink(self,S,kmax):
        q=self.q;d=self.d
        if S.rank:
            VV=nullbasis(S)
            self.d=VV.shape[1]
            self.R=(self.R@VV)%q
        Q=max(powers_used(kmax))
        for (r,a),Z in list(self.fx.items()):
            if r<self.r and a<=self.r-Q:
                del self.fx[r,a]
            elif S.rank:
                self.fx[r,a]=(Z@VV[:Z.shape[1]])%q
        return self.d
    def go(self,end=14,kmax=4,seed=492):
        rng=np.random.default_rng(seed)
        q=self.q;n=self.n
        for r in range(end+1):
            fresh=self.next()
            self.read()
            S=Stream(self.d,q)
            print('r',r,'H',len(self.a[r][0]),'new',fresh,'d',self.d,'t',round(monotonic()-self.t,2),flush=True)
            for k in range(3,kmax+1):
                data=self.active(k)
                if data is None:continue
                req,A=data
                hs=list(haall(2*n,k))
                hs.sort(key=lambda a:abs(2*a-k-2))
                count=24
                while hs:
                    keep=[]
                    for ha in hs:
                        y=measurements(2*n,n,k,ha,count,q,rng,kind='monomial')
                        B=combine(y,req,q)
                        V=(B.astype(np.float64)@A)%q
                        if S.add(V)>=5:keep.append(ha)
                    hs=keep
                print(' k',k,'nu',r-max(powers_used(k)),'took',S.processed,'rank',S.rank,'left',self.d-S.rank,
                     'read',S.adds(self.R) if len(self.R) else '-','t',round(monotonic()-self.t,2),flush=True)
                if len(self.R) and not S.adds(self.R)[0]:return S
            self.shrink(S,kmax)
def run(e=6,end=14,kmax=4,n=43,q=251):
    return Jet(n,e,q).go(end,kmax)
if __name__=='__main__':
    run(*map(int,sys.argv[1:]))
