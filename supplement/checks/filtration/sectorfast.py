"""Fast formal-sector pilots for a single excitation."""
from rankblock import Stream
from fast import *

def fastcheck(n,e,q=251,kmax=5,limit=0,seed=275):
    L=n-e
    s=Spin(n,L,q)
    S=Stream(s.size,q)
    rng=np.random.default_rng(seed)
    t=monotonic()
    print('sector',n,L,'size',s.size,'q',q,flush=True)
    P,w=Pair(s).data(13)
    W=Bridge(s).data(w)
    print(' paired probes ready',round(monotonic()-t,2),flush=True)
    assert matrix(W,q).rank()==len(W[0])
    for k in range(3,kmax+1):
        req,tab=rawspin(s,k)
        hs=list(haall(s.N,k))
        hs.sort(key=lambda a:abs(2*a-k-2))
        rounds=0
        maxrounds=(limit or (2*S.N//len(hs)+100))//32+1
        while hs and rounds<maxrounds:
            drop=[]
            for ha in hs:
                count=32
                T=np.zeros((count,s.size),np.int64)
                Y=measurements(s.N,s.n,k,ha,count,s.q,rng)
                X=combine(Y,req,s.q)
                for pos,V,a,b in tab:T[:,pos]+=X[:,a:b]@V
                if S.add(T%q)<10:drop.append(ha)
            hs=[a for a in hs if a not in drop]
            rounds+=1
        R=S.apply(P).astype(np.int64)
        r=matrix(R,q).rank()
        # linear dependence of probes on ker T: compare column spaces
        more=matrix(np.column_stack((R,W)),q).rank()
        print(' k',k,'rank',S.rank,'null',S.N-S.rank,'probes',r,'with W',more,'used',S.processed,'t',round(monotonic()-t,2),flush=True)
        if r==len(W[0])-1 and more==len(W[0]):break
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    if args:fastcheck(*args)
    else:
        for n in (11,12,13,15):fastcheck(n,6)
