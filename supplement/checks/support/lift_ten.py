"""Final ten-electron rank checks after ten.py.
Use centered polynomial vector fields to minimize jet interpolation."""
from nine import JetSample
from lift import *
from ten import K9

@cache
def getU(d):
    return np.load(here/f'trial-10-{d}.npy')

def leading(R):
    if not len(R):return []
    return [int(np.flatnonzero(q)[-1]) for q in R]

def derive(k,d,A,l,columns):
    # l=0 means multiplication by E2, l=1,2 are centered V_l.
    s=1 if l==1 else 2
    target=idx(k,d)
    active={x:i for i,x in enumerate(columns)}
    out=np.zeros((len(A),len(columns)),np.int64)
    def place(m,q):
        if not q:return
        i=active.get(target[tuple(sorted(m))])
        if i is not None:out[:,i]+=q*A[:,j].astype(np.int64)
    for j,m in enumerate(mons(k,d-s)):
        if l==0:
            place(m+(2,),1)
            continue
        if l==2:place(m+(2,),-2*k*len(m))
        for i,r in enumerate(m):
            t=m[:i]+m[i+1:]
            if r+l<=k:
                place(t+(r+l,),(-1)**l*k*(r+l))
            if r>2:place(t+(r-1,l+1),(-1)**(l+1)*(l+1)*(k-r+1))
    return out%P

def projected_span(k,d,A,U):
    col=leading(U)
    assert len(set(col))==len(col)
    b=Basis(len(col),len(col))
    for l in [1,0,2]:
        if b.used==len(col):break
        Y=derive(k,d,A[d-(1 if l==1 else 2)],l,col)
        b.add(Y)
    info('fields',d,'rank',b.used,'U',len(U))
    if b.used==len(U):return U
    M=arr(mat(U[:,col]).inv())
    return ((b.rows[:b.used].astype(np.int64)@M%P)@U)%P

def lowten():
    target={46:3,47:9,48:30,49:63,50:141}
    I={}
    k=10
    G=JetSample(10,169)
    for d,h in target.items():
        U=getU(d)
        R=(np.empty((0,dim(k,d)),np.int64) if d<48 else projected_span(k,d,I,U))
        I[d]=G.get(d,U,R,upper=h)
        assert len(I[d])==h
        np.save(here/f'ideal-10-{d}.npy',I[d].astype(np.uint16))
    info('ten verified lower ranks',target)

def continue_check(high):
    I=Initial(10,[0])
    V=Initial(10,[0])
    k=10
    D={}
    g=None
    for d in range(46,high+1):
        U=getU(d)
        lead=leading(U)
        V.add_mons(0,[mons(k,d)[i] for i in lead])
        if d<=50:
            X=np.load(here/f'ideal-10-{d}.npy')
            rev=reduced(X[:,::-1])
            I.add_mons(0,[mons(k,d)[-1-i] for i in pivots(rev)])
        else:
            X=projected_span(k,d,D,U)
            if len(X)<len(U):
                info('additional jets required',d,len(U)-len(X))
                if g is None or g.n<len(U):
                    del g
                    g=JetSample(k,len(U))
                X=g.get(d,U,X)
            if len(X)!=len(U):
                raise RuntimeError(('potential gap',d,len(U)-len(X)))
            I.add_mons(0,[mons(k,d)[i] for i in lead])
        D[d]=X
        if d>48:del D[d-3]
        A=divisibility(add(I.num(),V.num(),-1),k)
        info('ten ideal',d,I.count(),V.count(),'poly',None if A is None else [(i,n) for i,n in enumerate(A) if n])
    if high==55:
        assert (V.count(),I.count())==(436,529)
        assert [(i,n) for i,n in enumerate(A) if n]==[(48,15),(49,25),(50,28)]
        assert TABLE[k]==add([1],I.num(),-1)
        print('verified K',10,add([1],I.num(),-1),flush=True)
    return A

if __name__=='__main__':
    if not __debug__:raise RuntimeError("run without -O")
    if "--low" in sys.argv:lowten()
    else:continue_check(int(sys.argv[1]) if len(sys.argv)>1 else 55)
