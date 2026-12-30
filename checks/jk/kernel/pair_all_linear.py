"""Linear initial forms of the six-row presentation."""
from pair_local import *
from itertools import combinations_with_replacement as cwr
from collections import defaultdict,Counter
from math import gcd
def colset(k):
    return sorted((j,b) for j in range(k-3) for b in range(3))
def w(k,C):
    return sum(k-b+j for j,b in C)-comb(k-3,2)
@cache
def pcoeff(k,b,i):
    # coeff of e_i z^(k-b-i) in f^(b)-const*z^(3-b)f'''
    return (-1)**i*(comb(k-i,b)*comb(k,3)-comb(k-i,3)*comb(k,b))
def linear(k,c,r):
    j,b=c
    i=k-b+j-r
    if 2<=i<=k and r>=j:return i,pcoeff(k,b,i)
    return 0,0
@cache
def lcol(k,c):
    ans=[]
    for r in range(k-3):
        i,v=linear(k,c,r)
        ans.append((r,vars0(k)[i]*v))
    return ans
@lru_cache(maxsize=6000)
def detlin(k,C):
    if not C:return {0:vars0(k)[0]}
    V=detlin(k,C[:-1]);B={}
    for i,v in lcol(k,C[-1]):
        if not v:continue
        for m,f in V.items():
            if m>>i&1:continue
            g=f*v
            if (m>>i).bit_count()%2:g=-g
            u=m|1<<i
            if u in B:B[u].iadd(g)
            else:B[u]=g
    return B
def mon(k,L):
    return tuple(L.count(i) for i in range(1,k+1))
def gen(k,method='fft'):
    q=k-3
    for C in combinations(colset(k),q):
        if method=='fft':
            a=sum(b==0 for j,b in C)
            d=sum(b==2 for j,b in C)
            if not all(j<([a,q-d,q][b]) for j,b in C):continue
        yield C
def matrix0(k,G):
    I=defaultdict(list);J=defaultdict(list)
    for c in G:I[w(k,c)].append(c)
    for L in cwr(range(2,k+1),k-3):J[sum(L)].append(mon(k,L))
    out={}
    for t,g in sorted(I.items()):
        idx={l:i for i,l in enumerate(sorted(J[t]))}
        F=[detlin(k,c).get((1<<(k-3))-1,vars0(k)[0]*0) for c in g]
        A=coords(F,idx)
        H=piv(A.transpose()); b=piv(A)
        if b:
            inv=nmod_mat([[A[i,j] for j in b] for i in H],P).inv()
            out[t]=([list(idx)[j] for j in b],[g[i] for i in H],inv)
    return out
def describe(k):
    G=list(gen(k));D=matrix0(k,G)
    lead={tuple(i+1 for i,v in enumerate(m) for p in range(v)) for L,T,Q in D.values() for m in L}
    print('k, flags, primitive',k,len(G),len(lead),[(t,len(m)) for t,(m,_,_) in D.items()])
    lost=[(U,j) for U in lead for j in range(U[0]+1,k+1) if tuple(sorted(U[1:]+(j,))) not in lead]
    assert not lost and len(G)==3**(k-3) and max(sum(u)-2 for u in lead if u[0]==2)==k*(k-4)
    print('linear syz',sum(k-u[0] for u in lead),'colon2',max(sum(u)-2 for u in lead if u[0]==2))
    return D



def cofactor(k,D):
    import random
    q=k-3
    Q={}
    rows=defaultdict(list)
    E=defaultdict(list);piv0={}
    for t,(L,T,H) in D.items():
        for j in range(2,k+1):
            piv0[j,t]=len(E[j+t])
            E[j+t].extend([j]*len(L))
    for C in combinations(colset(k),q):
        t=w(k,C)
        if t not in D:continue
        M=detlin(k,C).get((1<<q)-1)
        if M:
            L,T,H=D[t];Q[C]=(nmod_mat([[int(M[u]%P) for u in L]],P)*H).tolist()[0]
    J=list(combinations(colset(k),q+1));random.Random(173).shuffle(J)
    ranks=defaultdict(int)
    goal={t:sum(1 for d,(L,_,_) in D.items() if 2<=t-d<=k for u in L if t-d>next(i+1 for i,a in enumerate(u) if a)) for t in E}
    def test(t):
        if not rows[t]:return
        A,r=nmod_mat(rows[t],P).rref()
        rows[t]=A.tolist()[:r];ranks[t]=r
    for C in J:
        t0=w(k,C)
        for r in range(q):
            t=t0-r
            if not goal.get(t) or ranks[t]>=goal[t]:continue
            v=[0]*len(E[t])
            for i,c in enumerate(C):
                j,u=linear(k,c,r)
                if not u:continue
                A=C[:i]+C[i+1:]
                if A not in Q:continue
                z=piv0[j,t-j]
                for a,b in enumerate(Q[A]):v[z+a]=(v[z+a]+u*(-1)**i*int(b))%P
            if any(v):rows[t].append(v)
            if len(rows[t])>=ranks[t]+100:test(t)
    for t in E:test(t)
    print('cofactor',k,'want',sum(goal.values()),'got',sum(ranks.values()),'gaps',[(t,goal[t]-ranks[t]) for t in E if goal[t]!=ranks[t]],flush=True)


    assert all(ranks[t]==goal[t] for t in E)
    print('checked independent shadow size',sum(len(E[t])-ranks[t] for t in E),flush=True)
if __name__=='__main__':
    assert __debug__
    for k in range(5,10):cofactor(k,describe(k))
