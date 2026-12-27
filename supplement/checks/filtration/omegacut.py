"""T3,T4 on unrestricted translated Omega0. C_d,D_d labels as penalty.
Fix l ordinary positions, let k-1 go to the contact, the others to specified
final shifts after division by z^{2(k-1)}. Extra spectators are untouched.
"""
from penalty import *
def row(d,b):
    return 2*d+1+b
def dec(h):
    return (h-1)//2,int(h%2==0)
def unmask(S):
    return tuple(i for i in range(S.bit_length()) if S>>i&1)
@cache
def move(h,maxu=5):
    d,b=dec(h)
    return [(i,h-2*i,(-1)**i*comb(d+b,i)) for i in range(min(d+b,maxu)+1)]
@cache
def trans(A,maxu):
    if not A:return {() : 1}
    T=defaultdict(int)
    for i,h,c in move(A[-1],maxu):
        for S,v in trans(A[:-1],maxu-i).items():
            if h in S:continue
            D=(*S,h)
            T[tuple(sorted(D))]+=c*v*sg(D)
    return tidy(T)
def sft(A):
    return sum((j-1)//2 for j in A)
@cache
def tcontact(k,u,N,lam):
    # N labels in the contact. lam = decrements at the spectator variables.
    T=0
    for target,w in CHANNELS[k].items():
        if u not in target:continue
        s=target.index(u)
        for Y in permutations(target[:s]+target[s+1:]):
            b=tuple(y-dec(h)[0] for y,h in zip(Y,N))
            if min(b)<0:continue
            mu=prod(z for z,h in zip(b,N) if not h%2)
            if mu:T+=(-1)**s*sg(Y)*w*mu*northcoeff(tuple(sorted(b)),lam)
    return T
@cache
def neg(S,lam):
    d=32
    R=tuple((dec(h)[0]+d,1-dec(h)[1],dec(h)[1]) for h in S)
    return {tuple(x-2*d for x in unmask(key)):v for key,v in multiply(R,tuple(-a for a in lam)).items()}
def hval(k):
    return sum(next(iter(CHANNELS[k])))-(k-1)*(k-2)
@cache
def Olocal(k,A):
    # A occupancy, as encoded by C_d or D_d, ascending
    t=sft(A)
    out=defaultdict(int)
    for B,coeff in trans(A,max(max(x) for x in CHANNELS[k])).items():
        u=t-sft(B)
        if all(u not in line for line in CHANNELS[k]):continue
        for N in combinations(B,k-1):
            Y=tuple(i for i in B if i not in N)
            a=sg((*N,*Y))*coeff
            diff=hval(k)-u-sft(N)
            if diff<0:continue
            for lam in parts(diff,2*k-2,len(Y)):
                c=tcontact(k,u,N,lam)
                if c:
                    for h,d in neg(Y,lam).items():out[h]+=d*a*c
    return tidy(out)
def cuts(l,t,dead,kmax=4,show=0):
    A=[a for a in monomial_basis(l,t-compact(l)) if all(not set(x).issubset(a) for x in dead)]
    eq=defaultdict(dict)
    for a in A:
        for k in range(3,min(l+1,kmax)+1):
            for y,v in Olocal(k,a).items():eq[k,y][a]=v
    if not A:return True
    T=np.array([[v.get(a,0) for a in A] for v in eq.values()],object).reshape(-1,len(A))
    M=matrix(T)
    r=M.rank()
    K=nullrows(M)
    kill=[a for j,a in enumerate(A) if not K[:,j].any()]
    print('l,t',l,t,'#',len(A),'r',r,'dead',len(kill),kill[:8])
    if show:
        print('basis',A)
        if show==2:
            for label,R in eq.items():print(' ',label,R)
        print('null',K[:5].tolist())
    if r<len(A):return False
    dead.extend(kill)
    return True
def run(kmax=4,L=8,show=0):
    dead=[]
    for l in range(3,L+1):
        for t in range(compact(l),compact(l)+8):
            if not cuts(l,t,dead,kmax,show):break
    return dead
def pairtest(r=3,q=1,kmax=3):
    L=tuple(range(2*r+3))
    H=[I for I in combinations(range(7),2) if sft(I)==q]
    A=[tuple(t for t in L if t not in I) for I in H]
    Y=defaultdict(dict)
    for a in A:
        for k in range(3,kmax+1):
            for i,v in Olocal(k,a).items():Y[k,i][a]=v
    M=np.array([[w.get(a,0) for a in A] for w in Y.values()],object)
    R=matrix(M)
    print('r',r,'q',q,'equations',len(Y),'pairs',H,'rank',R.rank(),'K',nullrows(R).tolist(),flush=True)
    return H,A,Y
if __name__=='__main__':run(*map(int,sys.argv[1:]))
