"""Fixed-size top-tail system. The active slots are indexed relative to n."""
from cap_cert import *
def data():
    return [('f',0,i) for i in (3,2,1)]+[('f',1,i) for i in (2,1)]+[(q,i,d) for q in (0,1) for i in range(4) for d in (range(1,2) if i==0 else range(2))]
def top(n,Z):
    def uvcoord(h):
        d,b=dec(h)
        return [(2*d,-1),(2*d+3,1)] if b else [(2*d,5*n-2-d),(2*d+3,d+1)]
    q,i,b=Z
    if q=='f':raise ValueError(Z)
    o=defaultdict(int)
    for (H,j),x in gen_ext(q,b,n-i,n-5-q+i).items():
        for p in product(*map(uvcoord,H)):
            t=tuple(h for h,v in p)
            if min(t)<0 or max(t)>2*n+1 or len(set(t))!=3:continue
            o[tuple(sorted(t))]+=sg(t)*prod(v for h,v in p)*x
    return tidy(o)
def sheet(n,cut=-5):
    # Full support has two low shifts (sum at most 2) and one index n-3..n.
    L=data()
    A=[top(n,z) if z[0]!='f' else None for z in L]
    W=[];labs=[]
    M=2*n-5
    for a,b in combinations(range(10),2):
        for d in range(7,-1,-1):
            H=(a,b,2*n+1-d)
            w=shiftc(H)
            if M-w<=n+cut:continue
            hh=sum(h%2 for h in H)-1
            z=[]
            for l,T in zip(L,A):
                if T is not None:z.append(T.get(H,0));continue
                if hh!=l[1]:z.append(0);continue
                K=tuple(sorted(H,key=lambda h:h%2!=hh))
                x,y,u=[h//2 for h in K];i=n-l[2]
                z.append(sg(K)*(M+hh+2*i-3*(x+y-1+u)) if x<=i<y else 0)
            labs.append((a,b,d));W.append(z)
    return np.array(W,object),labs
def vector(n):
    return [(5*n-1)*(n-3) if z==('f',0,1) else (-1)**z[0] if z[0]!='f' and z[1]==0 else 0 for z in data()]
def certify():
    V,H=sheet(30)
    J=piv(V)
    I=piv(V[:,J].T)
    print('size',len(H),len(J),len(data()),flush=True)
    assert len(J)+1==len(data())
    D=[]
    for n in range(12,12+len(J)*5+1):
        X,L=sheet(n)
        assert L==H
        assert not (X@np.array(vector(n),object)).any()
        D.append(int(matrix(X[I][:,J]).det()))
    A=interp_int(D)
    print('deg',A.degree(),'sign',sign(A),'fac',factors(A),flush=True)
    rec={'rows':[H[i] for i in I],'cols':J,'labels':data(),'det':basic(A)}
    Path('cert/cap_tail.json').write_text(json.dumps(rec,indent=1),encoding='utf8')
if __name__=='__main__':certify()
