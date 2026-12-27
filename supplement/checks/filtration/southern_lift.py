"""Single constructive witness of one more exact double multiplet.
Build the integral conditions in chunks, choose a square system by reduction,
and check every original integral equation on the reconstructed rational column.
"""
from subhigh import *
import gc
def reduced_cols(M,q):
    X,r=matrix(M,q).rref()
    R=np.array(X.tolist()[:r],np.int64)
    I=np.argmax(R!=0,axis=1).tolist()
    return I,R
def pick(A,q):
    piv=[];rows=[];n=len(A[0])
    for k in range(0,len(A),300):
        M=(A[k:k+300]%q).astype(np.int64)
        for ids,B in piv:M=(M-M[:,ids]@B)%q
        if not M.any():continue
        ids,_=reduced_cols(M.T,q)
        rows.extend(k+i for i in ids)
        piv.append(reduced_cols(M[ids],q))
    C=np.vstack([A[i] for i in rows])
    return rows,C
def mix(n=7,L=1,top=3,q=65521):
    t=monotonic()
    R,xy=probes(n,L,q)
    lh=tuple((l,h) for l in range(2,top+1) for h in range(l,top+1))
    s=Duo(n,L,q,lh)
    a=Duo(n,L,None,lh)
    for lab,W in a.chain.items():s.chain[lab][:]=np.array(W%q,np.int64)
    for lab,C in a.pairs.items():
        for k,v in C.items():s.pairs[lab][k]=v%q
    f=Electronic(s)
    P=np.array([f.eval(w,x) for w,x in xy])
    b=Spin(n,L,None,low=2)
    A=np.array([directZ(b,w,x) for w,x in xy],dtype=object)
    P=np.column_stack([np.array(A%q,np.int64),P])
    width=P.shape[1]
    T=[];sizes=[]
    print('n L top',n,L,top,'size',width,'single',b.size,flush=True)
    rnk=lambda M:matrix(M,q).rank()
    C=np.zeros((0,width),object)
    for k in CHANNELS:
        key=f'south_{n}_{L}_{top}_k{k}'
        path=Path('scratch');path.mkdir(exist_ok=True)
        name=path/(key+'.npy')
        if not name.exists():
            Y=joinY(sector(b,k,raw=True),sector2(a,k),b.size,a.size,a.dtype)
            M=2*n-k;e=excess(n,L,k)
            if k<=4:
                S=subtests(Y,M,width,None,k)
                print('  prior 3-4',len(S),'time',round(monotonic()-t,2),flush=True)
            else:S=np.zeros((0,width),object)
            G=highamps(Y,M,e,width,True,None)
            del Y
            clear2()
            V=np.vstack((S,G))
            del S,G
            np.save(name,V)
        else:V=np.load(name,allow_pickle=True)
        T.append(name)
        sizes.append(len(V))
        ids,C=pick(np.vstack((C,V)),q)
        del V
        gc.collect()
        K=nullrows(matrix(np.array(C%q,np.int64),q),q)
        Z=K@P.T%q
        print('k',k,'r',len(C),'null',len(K),'test',rnk(np.vstack((R,Z))),'of',len(xy),'time',round(monotonic()-t,2),flush=True)
    h=rnk(R)
    if rnk(np.vstack((R,Z)))==h:
        print('insufficient top',top,flush=True)
        return
    H=np.array(C%q,np.int64)
    js,W=reduced_cols(H,q)
    free=[j for j in range(width) if j not in js]
    test=(P[:,free]-P[:,js]@W[:,free])%q
    i=next(i for i,v in enumerate(test.T) if rnk(np.vstack((R,v)))>h)
    f0=free[i]
    x=matrix(C[:,js]).solve(matrix(-C[:,f0:f0+1]))
    v=[0]*width
    d=lcm(*[int(x[i,0].denominator) for i in range(len(js))])
    v[f0]=d
    for i,j in enumerate(js):v[j]=int(x[i,0]*d)
    assert d%q
    z=P@np.array([a%q for a in v],np.int64)%q
    assert (z==(test[:,i]*(d%q))%q).all()
    F=fmpz_mat([[a] for a in v])
    for name in T:
        M=np.load(name,allow_pickle=True)
        for i in range(0,len(M),100):assert (matrix(M[i:i+100])*F).is_zero()
        del M
    assert h+1==len(xy)
    record={'n':n,'L':L,'layers':lh,'q':q,'equations':sizes,'rational_null_vector':v,'ninput':width,'nsingle':b.size,'single':h,'target':len(xy),'probes':xy,'probe_vector_mod':z.tolist()}
    Path('cert',f'lift_{n}_{L}_{top}.json').write_text(json.dumps(record,indent=1),encoding='utf8')
    print('checked solution',n,L,'time',round(monotonic()-t,2),flush=True)
if __name__=='__main__':mix(*map(int,sys.argv[1:]))
