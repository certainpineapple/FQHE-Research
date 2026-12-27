"""Polynomialized opposite-pole angular relation. All input rows below
are polynomials in n and an optional free index. Columns are normalized."""
from angular import *
from opgen import gen
from itertools import product
from time import monotonic
def fl(n,k):
    z=1
    for j in range(k):z*=n-j
    return z
def det3(A,B,C):
    a,b,c=A; d,e,f=B; g,h,i=C
    return a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)
def triple(A,H):return (A[H[0]],A[H[1]],A[H[2]])
@cache
def fullnames(e=6):
    return tuple(tabs(e-2))+tuple(sorted(set(opos_r(16,e))|set(opos_r(28,e))))
@cache
def labels():
    Z=[]
    for v in range(4):
        for j in (0,1):
            Z.extend(('lo',v,j,i,l) for i in range(10) for l in range(10-i))
    for b,c in product((0,1),repeat=2):
        for d in range(9-b-c):
            Z.append(('sp',b,c,d))
    Z.extend(('ga',i) for i in range(len(gauge4())))
    for t,b in product((0,1),repeat=2):
        for i in range(20):Z.append(('fg',t,b,i))
    return tuple(Z)
class Poly:
    def __init__(self,n,e=6):
        self.n=n;self.P=P=4*n-2;self.F=5*n-3
        self.e=e
        self.ng=len(tabs(e-2))
        R=opos_r(n,e)
        self.cols=fullnames(e)
        assert set(R)<=set(self.cols)
        # length of the charge-four block is 69
        assert len(tabs(4))==69
        self.L=max(max(H) for H,j in self.cols)+1
        self.denom=den=fl(n,3)**3*fl(P,6)
        self.scales=[prod(fl(n,h//2) for h in H)*fl(P,j) for H,j in self.cols]
        self.y=[R.get(r,0)*(den//s) for r,s in zip(self.cols[self.ng:],self.scales[self.ng:])]
        self.gauges=gauge4()
        self.wt={}
        self.el={}
        self.qc={}
        self.fe={}
        self.gw={}
        for i in range(7):
            a,b=dec(i)
            W=[]
            for h in range(self.L):
                d,g=divmod(h,2)
                if b:u=(-1 if g else 1)*comb(n-d+g,a+1)
                else:u=(P+d if g else n-d-a)*comb(n-d,a)
                W.append(u*fl(n,d))
            self.qc[i]=W
        for I in (I for p in (1,0,-1) for I in combinations(range(7),2) if sum(dec(v)[0] for v in I)==p):
            self.fe[I]={}
            for H,j in self.cols:
                if H in self.fe[I]:continue
                x,y,z=H
                A=self.qc[I[0]];B=self.qc[I[1]]
                self.fe[I][H]=((A[y]*B[z]-A[z]*B[y]),(A[z]*B[x]-A[x]*B[z]),(A[x]*B[y]-A[y]*B[x]))
    def lowcol(self,b,i):
        if (b,i) not in self.el:
            self.el[b,i]=[((1 if h%2==0 else -1) if b else int(h%2==1))*fl(self.n-i,h//2) for h in range(self.L)]
        return self.el[b,i]
    def join(self,U):
        return U[:self.ng]+[sum(a*b for a,b in zip(U[self.ng:],self.y))]
    def low(self,j,B):
        A,Y,C=(self.lowcol(*h) for h in B)
        X=[fl(self.P-j,h) for h in range(7)]
        return self.join([det3(triple(A,H),triple(Y,H),triple(C,H))*X[q] for H,q in self.cols])
    def fieldrow(self,t,b,i):
        j=2*self.n-self.e-1-t-i
        E=defaultdict(lambda:[0]*self.L)
        for I,ju,h,w in gen(t,b,i,j):
            d,l=dec(h)
            p=d-i
            a=p+l
            x=E[I,ju-j]
            for v in range(self.L):
                r,g=divmod(v,2)
                z=fl(self.n-i,a+r)*fl(i+3,3-a)
                if not l:
                    z*=self.P+r if g else self.n-r-i-p
                elif g:
                    # -(binom(n-r,i+p+1)+binom(n-r,i+p))
                    z=-z-fl(self.n-i,r+p)*fl(i+3,3-p)
                x[v]+=w*z
        M=[0]*len(self.cols)
        for (I,u),A in E.items():
            ff=self.fe[I]
            beta=[fl(self.P-j,u+r)*fl(j+2,2-u) for r in range(7)]
            for m,(H,r) in enumerate(self.cols):
                x,y,z=ff[H]
                M[m]+=beta[r]*(A[H[0]]*x+A[H[1]]*y+A[H[2]]*z)
        return self.join(M)
    def calc(self,key):
        op,*v=key
        if op=='lo':
            h,j,a,b=v
            c=2*self.n-self.e-1+h-j-a-b
            return self.low(j,list(zip([0]*(3-h)+[1]*h,(a,b,c))))
        if op=='sp':
            b,c,d=v
            # j=2, H=V0,h_u,h_v. i1+i2=2n-8+b+c
            return self.low(2,[(1,0),(b,self.n-d),(c,self.n-8+b+c+d)])
        if op=='ga':
            i,=v
            return [a*b for a,b in zip(self.gauges[i][:69],self.scales)]+[0]
        if op=='fg':return self.fieldrow(*v)
        raise ValueError(key)
    def matrix(self,ids=None):
        if ids is None:ids=range(len(labels()))
        return np.array([self.calc(labels()[i]) for i in ids],object)
def pilot(n=32,q=65521):
    t=monotonic()
    A=Poly(n).matrix()
    print('n',n,'shape',A.shape,'t',round(monotonic()-t,2),flush=True)
    for k in ['lo','sp','ga','fg']:
        l=max(i for i,t in enumerate(labels()) if t[0]==k)+1
        U=A[:l]
        print(k,matrix(U[:,:-1]%q,q).rank(),matrix(U%q,q).rank(),flush=True)
    return A
if __name__=='__main__':pilot(*map(int,sys.argv[1:]))
