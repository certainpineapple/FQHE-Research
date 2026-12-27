"""Angular obstruction at the opposite pole: charges e=4 to 10."""
from grestrict import *
from math import prod,factorial
@cache
def tabs(r):
    return tuple((H,r-shiftc(H)) for H in combinations(range(2*r+7),3) if shiftc(H)<=r)
@cache
def opos_r(n,e=6):
    V0=V(e,11-e)[0]
    R=invariant(e,n,11-e)
    res=defaultdict(int)
    F=5*n-3
    for i,t in R.items():
        u,H=V0[i];j=wt(e,u,H)
        X=[]
        for h in H:
            d,b=dec(h)
            if b:X.append([(2*d,-d-1),(2*d+3,F+1-d)])
            else:X.append([(2*d,1),(2*d+3,1)])
        for items in product(*X):
            c=prod(a for _,a in items)
            if not c:continue
            K=tuple(h for h,y in items)
            if len(set(K))!=3:continue
            res[tuple(sorted(K)),j]+=sg(K)*t*c
    return {i:v for i,v in res.items() if v}
def step(H,j,n):
    P=4*n-2
    yield (H,j+1),P-j
    for k,h in enumerate(H):
        i,b=divmod(h,2)
        for x,y in ([(h+2,n-i),(h-1,-1)] if b else [(h+2,n-i)]):
            if x in H:continue
            Y=H[:k]+(x,)+H[k+1:]
            yield (tuple(sorted(Y)),j),y*sg(Y)
def jets(n,rmax=10):
    F=5*n-3
    S=opos_r(n)
    W={}
    for i,t in enumerate(tabs(4)):
        W[t]={i:1}
    for r in range(5,rmax+1):
        E=defaultdict(lambda:defaultdict(int))
        for (H,j),z in W.items():
            for y,v in step(H,j,n):
                for i,x in z.items():E[y][i]+=v*x
        u=fall(F+1,r-4)
        for y in tabs(r):
            if S.get(y,0):E[y][69]+=S[y]*u
        W=E
    return W
def fraw(X,n):
    # unnormalized G4,R on a vector in charge S at output 0.
    P=4*n-2
    def el(h,k):
        a,b=divmod(h,2);c,d=divmod(k,2)
        return ((-1 if b else 1) if d else int(b))*comb(n-a,c)
    def ev(H,j):
        a,b,c=H
        v=0
        for (Z,l),m in X.items():
            if l>P-j:continue
            x,y,z=Z
            t=el(a,x)*(el(b,y)*el(c,z)-el(b,z)*el(c,y))+el(a,y)*(el(b,z)*el(c,x)-el(b,x)*el(c,z))+el(a,z)*(el(b,x)*el(c,y)-el(b,y)*el(c,x))
            v+=t*comb(P-j,l)*m
        return v
    T=[ev(H,j) for H,j in tabs(4)]
    T.append(sum(ev(H,j)*v for (H,j),v in opos_r(n).items()))
    return T
def frm(t,i,b,n):
    X=defaultdict(int)
    j=2*n-7-t-i
    F=5*n-3
    def uvcoord(h):
        d,b=dec(h)
        return [(2*d,-1),(2*d+3,1)] if b else [(2*d,F+1-d),(2*d+3,d+1)]
    for (H,j),w in gen_ext(t,b,i,j).items():
        for p0 in product(*map(uvcoord,H)):
            Z=tuple(z for z,a in p0)
            if min(Z)<0 or max(Z)>2*n+1 or len(set(Z))<3:continue
            X[tuple(sorted(Z)),j]+=w*sg(Z)*prod(a for z,a in p0)
    return tidy(X)
def gauge4():
    T=[]
    for typ in (0,1):
        for i in range(6):
            z=[]
            for H,j in tabs(4):
                if sum(h%2 for h in H)!=typ+1:
                    z.append(0);continue
                hh=tuple(sorted(H,key=lambda t:t%2!=typ))
                a,b,c=(t//2 for t in hh)
                z.append(sg(hh)*(4+typ+2*i-3*(a+b-1+c)) if a<=i<b else 0)
            if any(z):T.append(z+[0])
    return T
def testrows(n,full=True):
    J=jets(n)
    low=[[J[y].get(i,0) for i in range(70)] for y in tabs(10) if y[1]<=1]
    low2=[fraw({(H,j):1},n) for H,j in cone(n,6,0)[0] if j==2 and 1 in H]
    T=[low,low2,gauge4()]
    if full:
        T.append([fraw(frm(t,i,b,n),n) for t in [0,1] for i in range(-1,n+1) for b in range(int(i<0 or i==n),2)])
    return T
def quick(n=15,q=251,full=1):
    T=testrows(n,full)
    Y=[]
    for t in T:
        Y+=t
        G=np.array(Y,object)
        a=matrix(G[:,:-1]%q,q).rank()
        b=matrix(G%q,q).rank()
        print('n',n,'block',len(t),'r',a,'both',b,flush=True)
    return G
if __name__=='__main__':quick(*map(int,sys.argv[1:]))
