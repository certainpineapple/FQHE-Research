"""Check independent double-exciton additions to the exceptional one-exciton images."""
from duoprobe import *
from small import coords,spin0,E
from direct import direct
from joint import scale
import json
def probes(n,L,q):
    s=Spin(n,L,q,low=0)
    T=np.load(f'qT_{n}_{L}.npy')
    T=np.pad(T,((0,0),(s.size-T.shape[1],0)))
    xy=coords(n,L)
    rows=[(np.array(w)+s.P+1,np.array(x)+s.P+1) for w,x in xy]
    P=np.array([direct(s,w,x) for w,x in rows])
    K=nullrows(matrix(T,q),q)
    R=(K@P.T)%q
    a=spin0(n,L)+int((n,L)==(4,2))
    assert matrix(R,q).rank()==a
    return R,xy
def witness(n,L,exact=0,top=2,q=65521):
    t=monotonic()
    Y,xy=probes(n,L,q)
    lh=tuple((i,j) for i in range(2,top+1) for j in range(i,top+1))
    d=Duo(n,L,q,lh)
    dz=Duo(n,L,None,lh) if exact else d
    if exact:
        for lab,W in dz.chain.items():
            d.chain[lab][:]=np.array(W%q,np.int64)
        for lab,R in dz.pairs.items():
            for k,v in R.items():d.pairs[lab][k]=v%q
    d.show()
    u=Electronic(d)
    J=np.array([u.eval(w,x) for w,x in xy])
    print('probes done',round(monotonic()-t,2),flush=True)
    T=[];rk=[]
    for k in CHANNELS:
        A=sector2(dz,k)
        clear2()
        T+=list(A.values())
        B=np.array(T,dtype=dz.dtype)
        M=np.array(B%q,np.int64)
        K=nullrows(matrix(M,q),q)
        r=M.shape[1]-K.shape[0]
        rk.append(r)
        V=K@J.T%q
        print(' k',k,'formal rank',r,'duo',matrix(V,q).rank(),'both',matrix(np.vstack([V,Y]),q).rank(),'of',len(xy),
              't',round(monotonic()-t,2),flush=True)
    if exact:
        assert matrix(B).rank()==rk[-1]
        data={'n':n,'L':L,'q':q,'lmax':top,'inputs':d.size,'formal_contact_ranks_mod':rk,'rank_T_checked_Q':True,
              'single':matrix(Y,q).rank(),'duo':matrix(V,q).rank(),'both':matrix(np.vstack([V,Y]),q).rank(),'Z':len(xy),
              'probes':xy}
        Path('cert',f'duo_{n}_{L}_{top}.json').write_text(json.dumps(data,indent=1),encoding='utf8')
    return dz,Y,J,T
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    if args:witness(*args)
    else:
        for n,L in sorted(E):
            if (n,L)!=(4,2):witness(n,L)
