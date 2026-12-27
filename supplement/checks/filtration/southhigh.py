"""Paired evaluation after the northern contact when one remaining derivative
can have arbitrary finite order. Factors are scaled by L^J relative to the
unmarked columns, L a common denominator for logarithmic derivatives.
"""
from subcontact import *
class HighFormula(Formula):
    def __init__(self,N,w,z,maxh,J):
        super().__init__(N,w,z,maxh)
        self.J=J
        L=self.L
        @cache
        def Rs(a,T):
            # L^(r+len(T))*partial_T H^{(r)}(a)/H(a), derivative acts on the ratio.
            W=[1]
            for v in self.w+self.z:
                if v==a:continue
                h=4 if v in self.w else 2
                c=L//(a-v)
                if v in T:D=[0,2*c*c,2*c**3]
                else:D=[comb(h,i)*c**i for i in range(h+1)]
                R=[0]*min(J+2,len(W)+len(D)-1)
                for i,x in enumerate(W):
                    for j,y in enumerate(D[:len(R)-i]):R[i+j]+=x*y
                W=R
            return tuple(fac(i)*v for i,v in enumerate(W))+(0,)*(J+2-len(W))
        @cache
        def mix(a,b,c,T):
            if min(b,c)<0:return 0
            r=0
            for i in range(1<<len(T)):
                x=tuple(t for j,t in enumerate(T) if i>>j&1)
                y=tuple(t for j,t in enumerate(T) if not i>>j&1)
                r+=Rs(a,x)[b]*Rs(a,y)[c]
            return r
        @cache
        def pair(a,b,c,T):
            return b*(b-1)*mix(a,b-2,c,T)-2*b*c*mix(a,b-1,c-1,T)+c*(c-1)*mix(a,b,c-2,T)
        self.Rs=Rs;self.mix=mix;self.pair=pair
        self.cache={}
    def coupling(self,a,j):
        if (a,j) in self.cache:return self.cache[a,j]
        Z=tuple(v for v in self.z if v!=a)
        Q=tuple(x for v in self.w if v!=a for x in self.wcol[v])
        L=self.L;J=self.J
        H=[]
        for mask in range(1<<len(Z)):
            C=tuple(self.zcol[v][(mask>>i)&1] for i,v in enumerate(Z))
            A=tuple(v for i,v in enumerate(Z) if mask>>i&1)
            h0=h1=h2=h3=0
            for r in range(1<<len(A)):
                U=tuple(v for i,v in enumerate(A) if r>>i&1)
                if len(U)>j:continue
                V=tuple(v for i,v in enumerate(A) if not (r>>i&1))
                if len(V)%2:continue
                m=self.hf(V)
                if a in self.z:
                    h0+=m*self.Rs(a,U)[j]
                else:
                    def h(b,c):return self.pair(a,b,c,U)*m
                    h0+=h(j,0)
                    h1+=h(j,1)
                    h2+=h(j,1)-h(j+1,0)
                    h3+=h(j,2)-h(j+1,1)
            if a in self.z:
                if h0:H.append((Q+C,h0*L**(J-j+1)*(-1)**self.z.index(a)))
            else:
                h0*=L**(J-j+2)
                h1*=L**(J-j+1)
                h2*=L**(J-j+1)
                h3*=L**(J-j)
                AA,B,Ap,Bp=self.special[a]
                W=[h2*x+h3*y+h0*z+h1*t for x,y,z,t in zip(AA,B,Ap,Bp)]
                R=[-h0*x-h1*y for x,y in zip(AA,B)]
                H.append((Q+C,W,R))
        self.cache[a,j]=H
        return H
    def coef(self,key):
        mark,mask=key
        if mark is None or mark[1]==2:return super().coef(key)*self.L**(self.J-2)
        n=self.n
        ids=unpack(mask)
        def det(cols):
            if not cols:return 1
            return int(fmpz_mat([[c[i] for i in ids] for c in cols]).det())
        d,j=mark
        t=0
        for a in self.z:
            f=a**(d+j)
            t+=f*sum(v*det(cols) for cols,v in self.coupling(a,j))
        for a in self.w:
            f=a**(d+j);fp=(d+j)*f//a
            for cols,C,R in self.coupling(a,j):
                last=[f*C[i]+fp*R[i] for i in ids]
                t+=((-1)**(n-2))*int(fmpz_mat([[c[i] for i in ids] for c in cols]+[last]).det())
        return t
def highamps(T,M,E,s,debug=False,q=None):
    labels=list(T)
    if not labels:return np.zeros((0,s),np.int64 if q else object)
    n=max(key[1].bit_length() for key in labels)
    J=max([2]+[key[0][1] for key in labels if key[0]])
    t=monotonic()
    A=[]
    for k in range(M//2,-1,-1):
        pts=points(M,E,k)
        if not pts:continue
        for w,z in pts:
            H=HighFormula(M,w,z,n,J)
            A.append([(H.coef(key)%q if q else H.coef(key)) for key in labels])
        if debug:print('  high M E k',M,E,k,'tests',len(pts),'time',round(monotonic()-t,2),flush=True)
    if not A:return np.zeros((0,s),np.int64 if q else object)
    W=np.array(list(T.values()))
    if q:return np.array(A,np.int64)@W%q
    return np.array((fmpz_mat(A)*matrix(W)).tolist(),object)
def pilot(n,L,top=3,exact=0,q=65521):
    import southpair
    southpair.amplitudes=highamps
    return southpair.test(n,L,exact,q,top)
if __name__=='__main__':
    pilot(*map(int,sys.argv[1:]))
