"""Simultaneous contact screen for ordinary single and double excitations."""
from southpair import *
from rational import directZ
def joinY(A,B,ns,nd,typ):
    Z={}
    for k in set(A)|set(B):
        a=np.zeros(ns+nd,typ)
        if k in A:a[:ns]=A[k]
        if k in B:a[ns:]=B[k]
        Z[k]=a
    return Z
def work(n,L,exact=0,top=2,q=65521,start=5,low=2):
    t=monotonic()
    R,xy=probes(n,L,q)
    lh=tuple((i,j) for i in range(2,top+1) for j in range(i,top+1))
    d=Duo(n,L,q,lh)
    a=Duo(n,L,None,lh) if exact else d
    if exact:
        for lab,W in a.chain.items():d.chain[lab][:]=np.array(W%q,np.int64)
        for lab,C in a.pairs.items():
            for k,v in C.items():d.pairs[lab][k]=v%q
    a.show()
    s=Spin(n,L,None if exact else q,low=low)
    f=Electronic(d);P=np.array([f.eval(w,x) for w,x in xy])
    if exact:
        A=np.array([directZ(s,w,x) for w,x in xy],dtype=object)
        A=np.array(A%q,np.int64)
    else:
        A=np.array([direct(s,np.array(w)+s.P+1,np.array(x)+s.P+1) for w,x in xy])*scale(s)%q
    P=np.column_stack([A,P])
    T=[];rr=[]
    for k in CHANNELS:
        Y=joinY(sector(s,k,raw=True),sector2(a,k),s.size,a.size,s.dtype)
        M=2*n-k;e=excess(n,L,k)
        if k>=start:
            assert start>=5
            B=amplitudes(Y,M,e,s.size+a.size,True,a.q)
        else:B=sufficient(Y,M,e,s.size+a.size,a.q)
        T.append(B)
        clear2()
        U=np.vstack(T)
        X=np.array(U%q,np.int64)
        K=nullrows(matrix(X,q),q)
        V=K@P.T%q
        z=matrix(np.vstack([V,R]),q).rank()
        rr.append(s.size+a.size-len(K))
        print(' k',k,'rank',rr[-1],'shared',matrix(V,q).rank(),'both',z,'of',len(xy),'t',round(monotonic()-t,2),flush=True)
    if exact:
        assert matrix(U).rank()==rr[-1]
        record={'n':n,'L':L,'layers':lh,'q':q,'ranks':rr,'rT_Q_checked':bool(exact),'ninput':a.size,'ninput_first':s.size,
           'single':matrix(R,q).rank(),'shared':matrix(V,q).rank(),'both':z,'target':len(xy),'probes':xy}
        Path('cert',f'mix_{n}_{L}_{top}.json').write_text(json.dumps(record,indent=1),encoding='utf8')
    return s,a,U,R,P
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    if args:work(*args)
    else:
        for n,L in sorted(E):
            if n>4:work(n,L)
