"""Exact north formal constraints on the compact odd window.
Power labels are (free output u, triple H of missing monomial rows, free input j).
The window is independent of n and includes BOTH rows at every shift 0,...,(M-1)/2.
"""
from odd import *
from edge import theta,northA,parts,splitR,ordrow,multiply,tidy,drow
from flint import fmpq_mat
import json
@cache
def outsouth(k,S,lam):
    m=2*k
    L=(m,)*(len(S)-len(lam))+tuple(m-h for h in reversed(lam))
    return multiply(tuple(map(ordrow,S)),L)
@cache
def chunk(M,e,k):
    buckets=defaultdict(lambda:defaultdict(int))
    _,ix=inp(M,e)
    for I in combinations(range(M+2),k+2):
        D=e+theta(k)-shift(I)
        S=tuple(i for i in range(M+2) if i not in I)
        if D<0 or D>2*k*(M-k):continue
        for lam in parts(D,2*k,M-k):
            vals={}
            for H,A,s in splitR(I,3):
                for u,c in northA(k,A,lam).items():
                    j=wt(e,u,H)
                    if 0<=j<=2*M-2:
                        vals[ix[u,H,j]]=s*c*(-1)**sum(I)
            if not vals:continue
            for label,z in outsouth(k,S,lam).items():
                for a,b in vals.items():buckets[label][a]+=b*z
    return tuple(t for x in buckets.values() if (t:=tidy(x)))
@cache
def plusmap(M,e):
    _,source=inp(M,e)
    next0=inp(M,e+1)[0]
    T={}
    for i,(u,H,j) in enumerate(next0):
        T[i]={source[a,B,wt(e,a,B)]:v for (a,B),v in drow(e,u,H).items()}
    return T
def pullsmall(Z,row):
    A=defaultdict(int)
    for idx,y in row.items():
        for i,x in Z[idx].items():A[i]+=x*y
    return tidy(A)
def normalized(row):
    if not row:return row
    g=gcd(*row.values())
    if row[min(row)]<0:g=-g
    return {i:v//g for i,v in row.items() if v}
def rows(M,e,k,limit=None):
    # d_{M-1} is the minimum for M-1 ordinary rows acting on Delta_{M-1}^2.
    q0=M*(M-1)+shift(tuple(range(M+2)))+1-e
    D=q0-refdeg(M-1)
    if limit is not None:D=min(limit,D)
    for r in range(D+1):
        pullers=[plusmap(M,a) for a in range(e+r-1,e-1,-1)]
        for row in chunk(M,e+r,k):
            for C in pullers:
                row=pullsmall(C,row)
            if row:yield normalized(row)
def expand(A,N,q=None):
    X=np.zeros((len(A),N),np.int64 if q else object)
    for i,row in enumerate(A):
        for j,z in row.items():X[i,j]=z%q if q else z
    return X
def selrows(M,e,kmax,limit=None,q=251,debug=True):
    t=monotonic()
    N=len(inp(M,e)[0])
    S=Stream(N,q)
    chosen=[];ranks=[]
    for k in range(3,kmax+1):
        r=S.rank; ix0=S.processed
        A=list(rows(M,e,k,limit))
        S.add(expand(A,N,q))
        chosen.extend(A[i-ix0] for i in S.ids[r:])
        ranks.append(S.rank)
        if debug:print(' odd k',M,e,k,'rows',len(A),'rank',S.rank,'t',round(monotonic()-t,2),flush=True)
    return chosen,ranks,S
def rawtest(M,e):
    # Sufficient set independent of n. For each Taylor degree, include the
    # full space of symmetric test polynomials divisible by (x-y)^(e-4)
    # and both coefficients of the upper orbital boundary parameter.
    _,idx=inp(M,e)
    w=[]
    for a in range(12-e):
        for i,v in enumerate(diag_sym(e-4+a,e-4)):
            for S in range(2):
                b=leaf(e+a,v,S)
                for l in range(a-1,-1,-1):b=Lplus(b,e+l)
                z={idx[u,H,wt(e,u,H)]:c for (u,H),c in b.items() if c}
                if z:w.append(((a,i,S),normalized(z)))
    return w
def lowerQ(M,e,n):
    # Integer form, with constant dimension and order even if a weight vanishes.
    _,idx=inp(M,e)
    P=4*n-2;m=n-1;F=5*n-3
    for H in combinations(range(M),3):
        for j in range(2*M-2):
            u=j-e+2+shift(H)
            if u<0:continue
            Z=defaultdict(int)
            if u:Z[idx[u-1,H,j]]+=F-u+1
            Z[idx[u,H,j+1]]-=P-j
            for i,h in enumerate(H):
                d,b=decode(h)
                terms=[(h+2,m+b-d)]
                if b:terms.append((h+1,-P))
                for a,t in terms:
                    if a in H:continue
                    K=H[:i]+(a,)+H[i+1:]
                    Z[idx[u,tuple(sorted(K)),j]]-=t*sg(K)
            yield tidy(Z)

def test(M,e,kmax,limit=None,exact=1):
    W=rawtest(M,e)
    t=monotonic()
    G,ranks,S=selrows(M,e,kmax,limit)
    X=[z for lab,z in W]
    q=S.q;N=S.N
    w0=expand(X,N,q)
    print('raw',len(X),'adds',S.adds(w0),'time',round(monotonic()-t,2),flush=True)
    S.add(expand(list(lowerQ(M,e,37)),N,q))
    print('with lowest',S.rank,'adds',S.adds(w0),'time',round(monotonic()-t,2),flush=True)
    if not exact:return
    A=matrix(expand(G,N))
    B=matrix(expand(X,N))
    K=nullrows(A)
    assert len(K)==N-len(G)
    C=matrix(K.T)
    R=B*C
    print('null',len(K),'rank of test',R.rank(),'time',round(monotonic()-t,2),flush=True)
    a=matrix(expand(list(lowerQ(M,e,0)),N))*C
    b=matrix(expand(list(lowerQ(M,e,1)),N))*C-a
    L=a+37*b
    print('pencil size',L.nrows(),L.ncols(),'rank',L.rank(),'joined',fmpz_mat(L.tolist()+R.tolist()).rank(),'t',round(monotonic()-t,2),flush=True)
    suffix='' if limit is None else f'_j{limit}'
    pref=Path('cert')/f"odd_{M}_{e}_{kmax}{suffix}.json"
    data={'M':M,'e':e,'kmax':kmax,'limit':limit,'ranks':ranks,'chosen':S.ids[:len(G)],'testlabels':[x for x,_ in W],
          'T_null_basis':K.tolist(),'A':a.tolist(),'B':b.tolist(),'Y':R.tolist()}
    pref.write_text(json.dumps(data,separators=(',',':'),default=int),encoding='utf8')
if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    if args:test(*args)
    else:
        for a in [(7,10,3),(7,10,5),(7,8,5)]:test(*a)
