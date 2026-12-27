"""Sufficient combined 3-4 and paired test. Screens arbitrary high southern marks."""
from subcontact import *
from southhigh import highamps
def trial(n,L,top=3,exact=0,q=65521,start=3,single=0,flavour=0):
    t=monotonic()
    R,xy=probes(n,L,q)
    lh=tuple((l,h) for l in range(2,top+1) for h in range(l,top+1))
    s=Duo(n,L,q,lh)
    a=Duo(n,L,None,lh) if exact else s
    if exact:
        for lab,W in a.chain.items():s.chain[lab][:]=np.array(W%q,np.int64)
        for lab,C in a.pairs.items():
            for k,v in C.items():s.pairs[lab][k]=v%q
    print('n L top',n,L,top,'size',a.size,flush=True)
    f=Electronic(s)
    P=np.array([f.eval(w,x) for w,x in xy])
    if single:
        b=Spin(n,L,a.q,low=2)
        if exact:
            A=np.array([directZ(b,w,x) for w,x in xy],dtype=object)
            A=np.array(A%q,np.int64)
        else:
            A=np.array([direct(b,np.array(w)+b.P+1,np.array(x)+b.P+1) for w,x in xy])*scale(b)%q
        P=np.column_stack([A,P])
    width=P.shape[1]
    T=[];rr=[]
    for k in CHANNELS:
        Y=sector2(a,k)
        if single:Y=joinY(sector(b,k,raw=True),Y,b.size,a.size,a.dtype)
        M=2*n-k;e=excess(n,L,k)
        if start<=k<=4 and not flavour:
            S=subtests(Y,M,width,a.q,k)
            T.append(S)
            print('  prior 3-4',len(S),'time',round(monotonic()-t,2),flush=True)
        if k>=start:A=highamps(Y,M,e,width,True,a.q)
        else:A=sufficient(Y,M,e,width,a.q)
        T.append(A)
        clear2()
        U=np.vstack(T)
        X=np.array(U%q,np.int64)
        K=nullrows(matrix(X,q),q)
        V=K@P.T%q
        z=matrix(np.vstack([V,R]),q).rank()
        rr.append(width-len(K))
        print(' k',k,'rank',rr[-1],'trial',matrix(V,q).rank(),'both',z,'of',len(xy),
               't',round(monotonic()-t,2),flush=True)
    if exact and not flavour:
        assert matrix(U).rank()==rr[-1]
        record={'n':n,'L':L,'layers':a.lh,'q':q,'ranks':rr,'rT_Q_checked':bool(exact),'ninput':width,'mix':single,'start':start,
           'single':matrix(R,q).rank(),'trial':matrix(V,q).rank(),'both':z,'target':len(xy),'probes':xy}
        Path('cert',f'sub_{n}_{L}_{top}_{single}_{start}.json').write_text(json.dumps(record,indent=1),encoding='utf8')
    return a,U,R,P
if __name__=='__main__':trial(*map(int,sys.argv[1:]))
