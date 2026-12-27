"""Rational checks on the complete highest-weight polynomial equations at N=7,9.
Only the necessary cluster bounds are used to prune the monomial basis.
No Jack normalization, differential ansatz, or paired-sector ansatz is used.
Python >=3.10, standard library. Run without -O.
"""
from itertools import permutations,combinations_with_replacement
from collections import Counter,defaultdict
from math import gcd
from functools import lru_cache
from fractions import Fraction as Q
if not __debug__: raise RuntimeError('assertions needed')
@lru_cache(None)
def order(N):
    # Maximum number of pairs k and lexicographically maximal grouping of centers
    def cost(k,g):
        s=N-2*k
        return 3*k*(k-1)+s*(s-1)+2*k*s+s*(k-g)+g*(g-1)
    return min(cost(k,g) for k in range(1+N//2) for g in range(int(k>0),k+1))
def basis(N,F,S):
    def visit(v=(),t=0):
        if len(v)==N:
            if t==S: yield v
            return
        j=len(v)+1
        a=max(v[-1] if v else 0,order(j)-t,S-t-(N-j)*F+order(N-j))
        for i in range(a,1+min(F,(S-t)//(N+1-j))):
            yield from visit(v+(i,),t+i)
    return list(visit())
def pivot(piv,row):
    r={j:t for j,t in row.items() if t}
    while r:
        i=max(r);s=piv.get(i)
        if s is None:
            g=gcd(*r.values())
            piv[i]={j:t//g for j,t in r.items()}
            return
        u,v=s[i],r[i];g=gcd(u,v);u//=g;v//=g
        if u!=1:r={j:t*u for j,t in r.items()}
        for j,t in s.items():
            if (a:=r.get(j,0)-v*t):r[j]=a
            else:r.pop(j,None)
        if r and max(r.values()).bit_length()>160:
            g=gcd(*r.values());r={j:t//g for j,t in r.items()}
def translation(B):
    A=defaultdict(dict)
    for j,v in enumerate(B):
        for i,a in enumerate(v):
            if a and (not i or v[i-1]!=a):
                w=v[:i]+(a-1,)+v[i+1:]
                A[w][j]=a*w.count(a-1)
    piv={}
    if len(B)>800:
        # Add redundant three-particle clustering equations as a sparse elimination order.
        I={v:j for j,v in enumerate(B)}
        triples=defaultdict(list)
        for q in combinations_with_replacement(range(max(b[-1] for b in B)+1),3):
            triples[sum(q)].append((q,len(set(permutations(q)))))
        for j,v in enumerate(B):
            for i in range(len(v)-2):
                if v[i+2]-v[i]<=1:
                    r=v[:i]+v[i+3:]
                    w={I[u]:c for q,c in triples[sum(v[i:i+3])] if (u:=tuple(sorted(r+q))) in I}
                    assert max(w)==j
                    piv[j]=w
                    break
        # Reduce to the uneliminated basis once, in increasing order.
        for j,row in piv.items():
            acc=defaultdict(int)
            for i,c in row.items():
                if i==j:continue
                if i not in piv:acc[i]+=c
                else:
                    for k,x in piv[i].items():
                        if k!=i:acc[k]-=x*c
            assert all(x%row[j]==0 for x in acc.values())
            piv[j]={k:x//row[j] for k,x in acc.items() if x}
            piv[j][j]=1
        for name,row in A.items():
            acc=defaultdict(int)
            for i,c in row.items():
                if i not in piv:acc[i]+=c
                else:
                    for k,x in piv[i].items():
                        if k!=i:acc[k]-=x*c
            A[name]={k:x for k,x in acc.items() if x}
    for v in sorted(A.values(),key=lambda v:(len(v),max(v,default=0))):
        pivot(piv,v)
        if len(piv)==len(B):break
    return piv
def vectors(B,piv):
    free=sorted(set(range(len(B)))-piv.keys())
    for l in free:
        x={l:Q(1)}
        for i,row in sorted(piv.items()):
            a=-sum((v*x.get(j,0) for j,v in row.items() if j!=i),Q(0))/row[i]
            if a:x[i]=a
        yield x
@lru_cache(None)
def delta(indices):
    v=defaultdict(int)
    for p in permutations(range(6)):
        q=tuple(sorted(a-b for a,b in zip(indices,p)))
        if q[0]>=0:v[q]+=(-1)**sum(b<c for i,c in enumerate(p)for b in p[i+1:])
    return {q:m for q,m in v.items() if m}
def six_rows(B,weights):
    co=defaultdict(int)
    for idx,t in zip([(0,1,4,7,9,12),(0,1,4,7,10,11),(0,1,5,6,10,11)],weights):
        for u,c in delta(idx).items():co[u]+=c*t
    M=defaultdict(dict)
    for j,b in enumerate(B):
        if (v:=co.get(b[:6],0)):M[b[6:]][j]=v
    return M
def mult(B,piv,L):
    p=piv.copy()
    for row in six_rows(B,L).values():pivot(p,row)
    return len(B)-len(p)
def coeff(v,x):return v.get(tuple(sorted(x)),0)
def test_local():
    B=basis(6,18,18);rows=translation(B)
    assert len(B)==74 and len(B)-len(rows)==3
    data=[]
    for x in vectors(B,rows):
        z={B[i]:v for i,v in x.items()}
        def ev(k,i,j):return sum(coeff(z,(0,0,h,k-h,i,j)) for h in range(k+1))
        c=sum(ev(6,i,12-i) for i in range(13))
        b=ev(6,5,7)
        a=ev(12,2,4)-b/4
        def measure(ind):return sum((v*z.get(t,0) for t,v in delta(ind).items()),Q(0))
        A=measure((0,1,4,7,9,12));B1=measure((0,1,4,7,10,11))+3*A
        C=measure((0,1,5,6,10,11))+3*B1-21*A
        assert A==-b/4 and B1==a+b/4 and C==c
        data.append([a,b,c])
    a,b,c=data
    assert sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
    print('Local map verified on the 3D space from 74 sorted monomials.')
def run(n):
    N=2*n+1;f=3*n-1
    ts=[(2,3),(1,2),(3,4),(7,2)]
    energies=[]
    print('N',N,'columns 2L, #basis, #low, multiplicities at',ts,flush=True)
    for l in range((n+1)//2+1):
        ll=2*l+(n+1)%2
        B=basis(N,f,(N*f-ll)//2);e=translation(B)
        row=[mult(B,e,(-12*u*u+52*u*v-40*v*v,3*u*u+12*u*v-8*v*v,u*u)) for u,v in ts]
        print(ll,len(B),len(B)-len(e),row,flush=True)
        energies.append(row)
    out=[sum((2*l+(n+1)%2+1)*a for l,a in enumerate(rr)) for rr in zip(*energies)]
    print('dimensions',out,flush=True)
    return out
if __name__=='__main__':
    test_local()
    assert run(3)==[15,10,10,10]
    assert run(4)==[16,12,12,12]
