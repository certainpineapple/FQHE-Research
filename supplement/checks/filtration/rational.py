"""Characteristic-zero evaluation of all one-exciton highest weights at paired configurations.
No floating point and no field lifting. One row per selected geometric sample."""
from direct import *
from flint import fmpq,fmpq_mat,fmpq_poly
from direct import sign
from joint import hweight
def integral(data):
    shape=data.shape
    L=[fmpq(x) for x in data.flat]
    den=lcm(*(int(x.denominator) for x in L))
    X=np.array([int(t*den) for t in L],dtype=object)
    return X.reshape(shape),den
def xm(A):return fmpz_mat(*A.shape,[int(x) for x in A.flat])
def lowZ(s,x):
    """Scale U_i by m+2, keeping the pure-level chain."""
    x=int(x);m=s.m;P=s.P
    def mono(k):return x**k if k>=0 else 0
    a=[mono(i) for i in range(m+1)]
    da=[i*mono(i-1) for i in range(m+1)]
    b=[0]*(m+1)
    db=[0]*(m+1)
    for i in range(m+3):
        c=-P*i
        a.append(c*mono(i-1));da.append(c*(i-1)*mono(i-2))
        b.append((m+2)*mono(i));db.append((m+2)*i*mono(i-1))
    return np.array([a,b,da,db],dtype=object)

def chartZ(s,w):
    g=len(s.orbs);k=len(w);d=g-2*k
    I=list(range(k))+list(range(s.m+1,s.m+1+k))
    J=[i for i in range(g) if i not in I]
    V=np.zeros((g,d),object)
    V[J]=np.eye(d,dtype=object)
    if k:
        pairs=[]
        for z in w:
            A,B,_,Bp=lowZ(s,z)
            pairs.extend([2*A+Bp,B])
        pairs=np.stack(pairs)
        M=xm(pairs[:,I])
        V[I]=np.array((-fmpq_mat(M).inv()*fmpq_mat(xm(pairs[:,J]))).tolist(),dtype=object)
        const=fmpq(sign(I+J)*M.det(),2**k)
    else:const=fmpq(1)
    K,den=integral(V)
    return K,const/(den**d)

def exteriorZ(R,Rp):
    d=R.shape[2]
    E=np.ones((1,1),object);Ep=np.zeros((1,1),object)
    for r,(A,Ap) in enumerate(zip(R,Rp)):
        ix,c,sg=wedgeidx(d,r)
        sg=sg.astype(object)
        F=(A[:,c]*sg).reshape(2,-1,len(sg))
        Fp=(Ap[:,c]*sg).reshape(2,-1,len(sg))
        E0=E[:,ix];Ep0=Ep[:,ix]
        E=(E0[None]*F[:,None]).sum(axis=-1).reshape(-1,len(ix))
        Ep=(Ep0[None]*F[:,None]+E0[None]*Fp[:,None]).sum(axis=-1).reshape(-1,len(ix))
    return E,Ep
def allholesZ(V,H):
    d=V.shape[1]
    tr,ix,sg=complement(d)
    i,j,k=H.T
    M=V[i];R=V[j];N=V[k]
    out=np.zeros((len(H),len(tr)),object)
    for z,(a,b,c) in enumerate(tr):
        out[:,ix[z]]=int(sg[z])*((R[:,b]*N[:,c]-R[:,c]*N[:,b])*M[:,a]
                           +(R[:,c]*N[:,a]-R[:,a]*N[:,c])*M[:,b]
                           +(R[:,a]*N[:,b]-R[:,b]*N[:,a])*M[:,c])
    return out

def numeratorsZ(s,w,z,derive):
    w=list(map(int,w));z=list(map(int,z))
    P=s.P;b=len(z)
    assert 2*len(w)+b==s.N-1
    V,det=chartZ(s,w)
    H=allholesZ(V,np.array(s.H,np.int64))
    f=det*4**len(w)
    for x,y in combinations(w,2):f*= (y-x)**8
    for x,y in combinations(z,2):f*= (y-x)**2
    for x in w:
        for y in z:f*= (y-x)**4
    D=fmpq_poly([1])
    for x in w:D*=fmpq_poly([-x,1])**4
    Q=[fmpq_poly([-y,1]) for y in z]
    for t in Q:D*=t**2
    R=[];Rp=[]
    for i,x in enumerate(z):
        A,B,Ap,Bp=lowZ(s,x)@V
        g=sum(fmpq(4,x-y) for y in w)+sum(fmpq(2,x-y) for j,y in enumerate(z) if j!=i)
        if i==0:
            gp=-(sum(fmpq(4,(x-y)**2) for y in w)+sum(fmpq(2,(x-y)**2) for y in z[1:]))
            dD=g*D-2*(D//Q[0])
        else:
            gp=fmpq(2,(x-z[0])**2)
            Ap=0*Ap;Bp=0*Bp
        R.append([A+B*g,B])
        Rp.append([Ap+B*gp+Bp*g,Bp])
    rows,den=integral(np.array([R,Rp],dtype=object))
    E,Ep=exteriorZ(*rows)
    W=[D];Wp=[dD]
    for mask in range(1,1<<b):
        i=(mask&-mask).bit_length()-1
        left=mask^(1<<i)
        U=-2*(W[left]//Q[i])
        Up=-2*(Wp[left]//Q[i])
        if i==0:Up-=2*(W[left]//(Q[i]**2))
        for j in range(i+1,b):
            if (left>>j)&1:
                h=fmpq(2,(z[i]-z[j])**2)
                hp=fmpq(-4,(z[i]-z[j])**3) if i==0 else 0
                rem=left^(1<<j)
                U+=h*W[rem]
                Up+=h*Wp[rem]+hp*W[rem]
        W.append(U);Wp.append(Up)
    polys,den2=integral(np.array([[[u[t] for t in range(P+1)]for u in arr] for arr in [W,Wp]],dtype=object))
    Y=xm(polys[0].T)
    A=xm(E);B=xm(H.T)
    T=(Y*A)*B
    Tp=(xm(polys[1].T)*A+Y*xm(Ep))*B if derive else None
    return np.array(T.tolist(),object),np.array(Tp.tolist(),object) if derive else None,f/(den**b*den2)

def directZ(s,w,x):
    assert s.q is None
    w=list(map(int,w));x=list(map(int,x))
    assert len(set(w+x))==len(w+x)
    act=np.zeros(s.size,dtype=object)
    groups={}
    for d,(ids,pos,C) in s.blocks.items():
        levels=np.array([s.joints[i] for i in pos])
        val,b=np.unique(levels,return_index=True)
        weights=np.array([[hweight(s.P,s.m,int(l),d,((j,1),)) for j in range(s.P+1)] for l in val],object)
        groups[d]=ids,pos,C,list(zip(b,list(b[1:])+[len(levels)])),weights
    for i,v in enumerate(w+x):
        pair=i<len(w)
        if pair:
            a,ap,scalar=numeratorsZ(s,w[:i]+w[i+1:],[v]+x,True)
        else:
            k=i-len(w)
            a,ap,scalar=numeratorsZ(s,w,x[:k]+x[k+1:],False)
        powv=np.array([v**j for j in range(s.F+1)],object)
        powd=np.array([0]+[j*(v**(j-1)) for j in range(1,s.F+1)],object)
        row=np.zeros(s.size,dtype=object)
        for d,(ids,pos,C,ranges,weights) in groups.items():
            j0=max(0,-d);j1=min(s.P,s.F-d)+1
            if j1<=j0:continue
            pw=powv[j0+d:j1+d,None]
            A=a[j0:j1,ids]
            if pair:
                A=pw*ap[j0:j1,ids]-powd[j0+d:j1+d,None]*A
            else:
                A=(-1)**k*pw*A
            vals=weights[:,j0:j1]@A
            for a0,(u,b) in enumerate(ranges):
                row[pos[u:b]]+=C[u:b]@vals[a0]
        act+=row*scalar
    Z,den=integral(act)
    assert den==1
    return Z

def checkZ(n,L,b,q=65521):
    t=monotonic()
    from joint import scale
    s=Spin(n,L);s1=Spin(n,L,q)
    k=n-b//2
    w=list(range(1,k+1));x=list(range(k+2,k+b+2))
    X=directZ(s,w,x)
    # Evaluate in the same spin basis, since the prime field nullspace convention may differ.
    for d,(a,idx,C) in s.blocks.items():
        s1.blocks[d]=a,idx,np.array(C%q,np.int64)
    Y=direct(s1,[z+50 for z in w],[z+50 for z in x])
    S=scale(s)
    assert not ((X-Y*S)%q).any()
    print('n L b',n,L,b,'rational/independent modular match',round(monotonic()-t,2),flush=True)
if __name__=='__main__':
    for a in [(4,2,2),(5,1,4),(6,0,6),(7,1,4),(8,0,2)]:checkZ(*a)
