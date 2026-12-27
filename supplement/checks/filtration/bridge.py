"""Basis in the two-hole paired electronic sector. Independent of the CF probe."""
from pair import *
from itertools import combinations_with_replacement
from collections import defaultdict
def labels(k,d):
    """Canonical independent K_ij. Term ((j,a),(l,b)) uses
       e_j(w) w_i^a e_l(w) w_j^b plus transpose. a=-1 uses e_j(w minus w_i).
    """
    for j,l in combinations_with_replacement(range(k+1),2):
        for a,b in [(0,0),(0,1),(1,1)]:
            if j+l+a+b==d:yield ((j,a),(l,b))
    for j in range(2,k):
        for l in range(k+1):
            for b in range(2):
                if j+l+b==d:yield ((j,-1),(l,b))
    for j,l in combinations_with_replacement(range(2,k),2):
        if j+l==d:yield ((j,-1),(l,-1))

def deriv(k,z):
    j,a=z
    if a==-1:
        if j==2:
            yield (1,0),k-2
            yield (0,1),-(k-2)
        else:yield (j-1,-1),k-j
    else:
        if a:yield (j,0),1
        if j:yield (j-1,a),k+1-j

def canon(x,y):
    j,a=x;l,b=y
    if a>=0 and b>=0:
        return (min(j,l),min(a,b)),(max(j,l),max(a,b))
    if a==b:return tuple(sorted((x,y)))
    return (x,y) if a<0 else (y,x)

def level(label):return sum(a==-1 for j,a in label)
def rep(k,L,q):
    d=k+1-L
    C=list(labels(k,d))
    R={r:i for i,r in enumerate(labels(k,d-1))}
    A=np.zeros((len(R),len(C)),np.int64)
    for j,(u,v) in enumerate(C):
        for t,c in deriv(k,u):A[R[canon(t,v)],j]+=c
        for t,c in deriv(k,v):A[R[canon(u,t)],j]+=c
    S=nullrows(matrix(A,q),q)
    assert not ((A@S.T)%q).any()
    assert len(S)==len(C)-len(R)
    levels=[max(level(label) for a,label in zip(row,C) if a) for row in S]
    assert levels.count(2)==int(d>=4 and d%2==0)
    return C,S,levels

def elementary(roots,q):
    W=polynomial(roots,q)[:,::-1]
    W[:,1::2]*=-1
    return W%q

class Bridge:
    def __init__(self,s):
        self.s=s
        self.k=k=s.n-1
        self.L=s.L
        self.q=q=s.q
        self.C,self.S,self.level=rep(k,s.L,q)
        self.top=s.L%2==s.n%2
        if self.top:self.level=[0]+self.level
        self.hd=[]
        if self.top:
            a=k+2
            self.hd=[(i,j) for i,j in combinations(range(a+1),2) if i+j==a+s.L]
            tr={(i,j):t for t,(i,j) in enumerate(((i,j) for i,j in combinations(range(a+1),2) if i+j==a+s.L+1))}
            A=np.zeros((len(tr),len(self.hd)),np.int64)
            for t,(i,j) in enumerate(self.hd):
                if i+1<j:A[tr[(i+1,j)],t]+=i+1
                if j<a:A[tr[(i,j+1)],t]+=j+1
            self.T=nullrows(matrix(A,q),q)
            assert len(self.T)==1
    def ordinary(self,W,x,y):
        q=self.q;s=self.s
        H=coeffs(s,W)[:,s.m+1:]
        X,_,A,b,_,_=coldata(s,W,x,2)
        Y,_,B,c,_,_=coldata(s,W,y,2)
        D=inv(y-x,q)
        a=(A-2*D[:,None]*b)%q
        z=(B+2*D[:,None]*c)%q
        C=np.zeros(len(W),np.int64)
        for (i,j),v in zip(self.hd,self.T[0]):
            R=0
            for (u,h,l,r),sig in perms(4):
                Bp=(a[:,l]*z[:,r]+(2*D**2%q)*(b[:,l]*c[:,r]%q))%q
                R+=sig*(H[:,i,u]*H[:,j,h]%q)*Bp
            C+=v*(R%q)
        return ((C%q)*powvec(X*Y%q,5,q)%q*((y-x)**2%q))%q
    def data(self,w):
        roots=w[:,:-2];x=w[:,-2];y=w[:,-1];q=self.q
        k=self.k
        e=elementary(roots,q)
        F={}
        for j in range(k+1):
            F[j,0]=np.broadcast_to(e[:,j,None],roots.shape)
            F[j,1]=(e[:,j,None]*roots)%q
        h=F[0,0]
        for j in range(1,k):
            h=(F[j,0]-h*roots)%q
            if j>=2:F[j,-1]=h
        W=polynomial(roots,q)
        alpha=(x[:,None]-roots)%q
        beta=(y[:,None]-roots)%q
        X=prodcols(alpha,q);Y=prodcols(beta,q)
        px=X[:,None]*inv(alpha.ravel(),q).reshape(roots.shape)%q
        py=Y[:,None]*inv(beta.ravel(),q).reshape(roots.shape)%q
        f={z:((f*px).sum(axis=1)%q,(f*py).sum(axis=1)%q,(f*(px*py%q))%q) for z,f in F.items()}
        scale=powvec(X*Y%q,4,q)*powvec((y-x)%q,3,q)%q
        lam=3*pow(7,-1,q)%q
        R=[]
        for i,j in self.C:
            u,v,r=f[i];a,b,t=f[j]
            T=(u*b+v*a+2*lam*((r*F[j]).sum(axis=1)%q))%q
            R.append((T*scale)%q)
        A=np.stack(R,axis=1)@self.S.T%q
        if self.top:A=np.column_stack((self.ordinary(W,x,y),A))
        return A

def sample(n,L,p=p,count=None,seed=123):
    import time
    t=time.time()
    s=Spin(n,L,p)
    f=Pair(s)
    b=Bridge(s)
    if count is None:count=s.size+len(b.level)+8
    A,w=f.data(count,seed)
    R=b.data(w)
    mid=time.time()
    if len(b.level):
        assert matrix(R,p).rank()==len(b.level)
        assert not ((b.data((w+11)%p)-R)%p).any()
    print('n L',n,L,'size',s.size,'W levels',b.level,flush=True)
    for l in sorted(set([2,3,max(s.joints)])):
        V=A[:,np.array(s.joints)<=l]
        r=matrix(V,p).rank()
        res=[]
        for j in range(3):
            I=R[:,np.array(b.level,dtype=int)<=j]
            r1=matrix(np.hstack([V,I]),p).rank()
            res.append(r+I.shape[1]-r1)
        print('    cutoff',l,'rank',r,'intersection w/o C added',res,'joint increment over C',[u-res[0] for u in res],flush=True)
    print('time',round(mid-t,3),round(time.time()-mid,3),flush=True)
    return s,A,R,b

if __name__=='__main__':
    for n in range(4,9):
        for L in range(n-4,-1,-2):
            sample(n,L)
