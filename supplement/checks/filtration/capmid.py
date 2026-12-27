"""Threshold n-5, necessary equations at 12<=n<30. Restrict outside (8)
to the five possible high gauge coefficients. Keep the full delta slack."""
from stencil import *
from capfield import allg
def run(n,q=251,seed=298,write=0,cut=1):
    t=monotonic();e=4
    Y,X,D=allg(n,e)
    g=np.array([D.index(('f',c,n-u)) for c,m in ((0,3),(1,2)) for u in range(1,m+1)])
    keep=np.array([2<=j<=n-5 for H,j in X])
    low=np.array([j<2 for H,j in X])
    inside=np.array([bool(not cut or allowed(H,j,n)) for H,j in X])
    a=np.flatnonzero(keep&inside)
    b=np.flatnonzero(keep&~inside)
    ext=Y[g][:,b].T
    if len(b):
        H0,den,s=matrix(ext).rref()
        ind=[next(i for i,x in enumerate(row) if x) for row in H0.tolist()[:s]]
        ext=ext[:,ind]
        assert matrix(ext%q,q).rank()==s
    else:s=0;ext=ext[:,:0]
    # one explicit direction in addition to j=2,D_-1
    top=(5*n-1)*(n-3)*Y[D.index(('f',0,n-1))]+Y[D.index((0,n,1))]-Y[D.index((1,n,1))]
    assert not top[~(keep|low)].any() and top[keep].any()
    free=sum(j==2 and 1 in H for H,j in X)+1
    assert not top[np.array([j<3 for H,j in X])].any() or top[keep&(np.array([j>=3 for H,j in X]))].any()
    cols=len(a)+s
    W=Slab(n,e,q,4);R=Stream(cols,q)
    rng=np.random.default_rng(seed+n)
    delta=len(delta_basis(n,e))
    print('n',n,'cols',cols,'ext',s,'delta',delta,'expect',free,flush=True)
    counts=defaultdict(int)
    def focus(F):
        return np.column_stack((F[:,a],F[:,b]@ext%q))
    for k in (3,4):
        if k==4:
            U=nullbasis(R).astype(np.int64)
            B=Stream(U.shape[1]+delta,q)
        else:B=R
        hs=list(range(k+3))
        hs.sort(key=lambda a:abs(2*a-k-2))
        while hs:
            nxt=[]
            for ha in hs:
                N=32
                if k==4 and delta:ab,E=nodes(n,ha,k,q,N,rng,e)
                else:ab=None
                row=W.rows(k,ha,N,rng,ab)
                assert not ((row@(top%q))%q).any()
                F=focus(row)
                if k==4:
                    F=F@U%q
                    if delta:F=np.column_stack((F,E))
                gain=B.add(F)
                counts[k,ha]+=N
                if gain>=2:nxt.append(ha)
            hs=nxt
        print(' k',k,'rank',B.rank,'free',B.N-B.rank,'need',free,'t',round(monotonic()-t,2),flush=True)
    ang=None
    if B.N-B.rank!=free:
        K=nullbasis(B).astype(np.int64)
        G=np.vstack((W.G,W.R))
        C=np.column_stack([G[:,low],focus(G)@U%q@K[:U.shape[1]]%q])
        ang=[matrix(C[:-1],q).rank(),matrix(C,q).rank()]
        print(' G&R',ang,'d',B.N-B.rank-free,flush=True)
    rec={'n':n,'cut':cut,'p':q,'seed':seed,'work':cols,'extra':s,'delta':delta,'T3':R.rank,'T4':B.rank,'free':B.N-B.rank,'expected':free,'angular':ang,'counts':{str(k):v for k,v in counts.items()}}
    if write:
        assert B.N-B.rank==free
        Path('cert',f'cap_mid_{n}.json').write_text(json.dumps(rec,indent=1),encoding='utf8')
    return rec
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):run(n,write=1)
