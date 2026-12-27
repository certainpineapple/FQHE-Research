"""Nine electrons. Local Hilbert numerator and escape from all lower conditions.
modulo 65521. Run together with the characteristic-zero checks. See lift.md.
"""
from lift import *

class JetSample:
    def __init__(self,k,n):
        rng=np.random.default_rng(150900+k)
        g=Gen(k,0)
        X=np.array([rng.choice(P,k,replace=False) for j in range(n)],np.int64)
        X=(X-X.sum(axis=1,keepdims=True)*pow(k,-1,P))%P
        g.X=X
        g.E=elementary(X)
        g.jet=falling_jets(X)
        g.n=n
        self.g=g
        self.k=k
        self.n=n
    def values(self,d):
        k=self.k;g=self.g
        def m(a):return a*(a-1)//2
        occ=[]
        for a in range(k+1):
            for b in range(k+1-a):
                c=k-a-b
                e=d-m(k)-m(a)-m(b)-m(c)+b+2*c
                if e>=0:occ.append((e,a,b,c))
        for e,a,b,c in sorted(occ):
            vals,A,B=g.factors(a,b,c)
            rows=[]
            for p in range(e+1):
                for U in mons(a,p,1):
                    xx=mult([A[i] for i in U],vals)
                    for V in mons(b,e-p,1):
                        v=mult([B[i] for i in V],xx).sum(axis=0)%P
                        rows.append(v)
                        if len(rows)>=40:
                            yield np.array(rows)
                            rows=[]
            if rows:yield np.array(rows)
    def get(self,d,U,R,upper=None):
        h=len(U)
        if not h:return R
        if upper is None:upper=h
        if upper>h or len(R)>upper:raise ValueError("upper bound")
        V=evalmons(self.g.E,self.k,d)[:,:h]
        M=U@V%P
        inv=arr(mat(M).inv())
        base=Basis(h,upper)
        base.add(R@V%P)
        count=0
        if base.used<upper:
            for q in self.values(d):
                base.add(q[:,:h])
                count+=len(q)
                if base.used==upper:break
        z=base.rows[:base.used].astype(np.int64)
        info('jets',self.k,d,base.used,'of',h,'products',len(R),'sampled',count)
        assert base.used>=len(R)
        if base.used==len(R):return R
        if base.used==h:return U
        return (z@inv%P)@U%P

def prove(k=9,dm=44,precomputed=False,save=False):
    I=Initial(k,[0])
    Ulead=Initial(k,[0])
    mod=None
    if not precomputed:
        seed=seeds(k-1,EXPECTED[k-1][0])
        mod=Module(k,seed,TABLE[k-1],dm)
    D={}
    g=None
    gaps=[]
    for d in range(dm+1):
        if precomputed:
            U=np.load(here/f'trial-{k}-{d}.npy').astype(np.int64) if d>=35 else np.empty((0,dim(k,d)),np.int64)
        else:U=mod.calc(d)
        R=shift_span(k,d,D)
        assert len(R)<=len(U)
        if len(U)>len(R):
            if g is None or g.n<len(U):
                del g
                g=JetSample(k,max(260,len(U)))
            R=g.get(d,U,R)
        if save and len(R):
            np.save(here/f'ideal-{k}-{d}.npy',R.astype(np.uint16))
        D[d]=R
        if len(U):Ulead.add_mons(0,[mons(k,d)[int(np.flatnonzero(row)[-1])] for row in U])
        if len(R):
            rev=reduced(R[:,::-1])
            I.add_mons(0,[mons(k,d)[-1-i] for i in pivots(rev)])
            if len(U)>len(R):gaps.append((d,len(U)-len(R)))
            v=add(I.num(),Ulead.num(),-1)
            A=divisibility(v,k)
            info('I',k,d,len(R),len(U),'initial',I.count(),Ulead.count(),'gaps',gaps,'poly',A)
            if precomputed:done=d>=42
            else:
                assert Ulead.num()==mod.U.num()
                done=add(add(Ulead.num(),mod.L.num()),multiply(add([1],TABLE[k-1],-1),[1]*k),-1)==[0]
            if done and A is not None and len(A)<=d+1:
                assert [(i,c) for i,c in enumerate(A) if c]==gaps
                assert add([1],I.num(),-1)==TABLE[k]
                assert gaps==[(36,8),(37,13),(38,12)]
                print('K',k,add([1],I.num(),-1))
                print('finite',k,d,I.count(),Ulead.count(),gaps,'precomputed',precomputed,flush=True)
                return
    raise RuntimeError("higher cutoff needed")
if __name__=='__main__':
    if not __debug__:raise RuntimeError("run without -O")
    prove(precomputed=('--trial' in sys.argv),save=('--save' in sys.argv))
