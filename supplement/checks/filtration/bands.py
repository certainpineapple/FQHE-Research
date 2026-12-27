"""Band-by-band input elimination for the two-pole restrictions."""
from pole import *
def nullbasis(stream):
    d=stream.N
    J=np.ones(d,bool);J[stream.pivots]=False
    K=np.zeros((d,d-stream.rank),np.float64)
    K[J]=np.eye(d-stream.rank)
    for I,V in reversed(stream.base):
        K[I]=(-(V.astype(np.float64)@K))%stream.q
    return K
class Layers:
    def __init__(self,n,e,r,s,B,q,extra=None):
        ix,W=spaces(n,e,r,s,B)
        self.dims=[sum(len(y) for (d,a),(z,y) in W.items() if d==b) for b in range(B+1)]
        self.idx=np.cumsum([0]+self.dims)
        self.q=q
        pieces=[[] for d in self.dims]
        def putrow(T):
            T={i:x for i,x in T.items() if x%q}
            if not T:return
            a,b=min(T),max(T)
            k=np.searchsorted(self.idx,a,side='right')-1
            assert b<self.idx[k+1],(a,b,k,self.idx)
            z=self.idx[k]
            pieces[k].append({i-z:x for i,x in T.items()})
        for T in lowerP(n,e,r,s,B):putrow(T)
        if extra:
            for T in extra:putrow(T)
        self.K=[]
        for j,R in enumerate(pieces):
            V=Stream(self.dims[j],q)
            addrows(V,R)
            self.K.append(nullbasis(V))
        self.full=sum(X.shape[1] for X in self.K)
    def apply(self,R):
        data=[]
        for i,K in enumerate(self.K):
            M=R[:,self.idx[i]:self.idx[i+1]]
            if M.any():data.append((M.astype(np.float64)@K)%self.q)
            else:data.append(np.zeros((len(M),K.shape[1]),np.float64))
        return np.column_stack(data).astype(np.int64)
def full(n=43,e=6,r=3,s=2,kmax=4,q=251,seed=163,B=5,end=12):
    t=monotonic();rng=np.random.default_rng(seed)
    G=Layers(n,e,r,s,B,q)
    R=G.apply(readP(n,e,r,s,B,q))
    print('size',n,e,r,s,G.full,'by levels',[x.shape[1] for x in G.K],'time',round(monotonic()-t,2),flush=True)
    S=Stream(G.full,q)
    for lev in range(end+1):
        old=S.rank
        for k in range(3,kmax+1):
            hs=[ha for ha in range(k+3) if max(ha,k+2-ha)<=r+1 and (not lev or min(ha,k+2-ha)<=s+1)]
            j=0
            while hs:
                nxt=[]
                for ha in hs:
                    A=sampleP(n,e,r,s,B,k,ha,24,q,rng,lev)
                    if not A.any():continue
                    if S.add(G.apply(A))>=6:nxt.append(ha)
                hs=nxt;j+=24
            y=S.adds(R)[0]
            print('lev k',lev,k,'rank',S.rank,'null',S.N-S.rank,'test',y,'t',round(monotonic()-t,2),flush=True)
            if not y:return S,R
        if lev>B+1 and S.rank==old:break
    return S,R
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    full(*args)
