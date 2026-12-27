"""Formal four-coordinate reduction of the two-mark functional."""
from penalty import *
from itertools import combinations_with_replacement
@cache
def dis(k):
    a=[]
    for b,c in blocks(k).items():
        a.extend((t,c) for t in set(permutations(b)))
    return a
@cache
def Jformal(R,marks=()):
    """R exterior ordinary basis; at a marked column substitute B instead of D."""
    n=len(R); out=defaultdict(int)
    for r in permutations(R):
        sign=sg(r)
        if any(r[j]%2 for j in marks):continue
        db=[decode(i) for i in r]
        for b,c in dis(n):
            weight=prod(b[i] for i,(_,u) in enumerate(db) if u and i not in marks)
            if not weight:continue
            y=tuple(j+d+int(i in marks) for i,(j,(d,_)) in enumerate(zip(b,db)))
            out[y]+=weight*sign*c
    return tidy(out)
def markedH(R,t):
    if t==0:return Jformal(R)
    if t==1:return Jformal(R,(2,))
    if t==2:return Jformal(R,(1,2))
    if t==3:
        # Multiplication coefficient alone, no derivative
        data=defaultdict(int)
        for h in R:
            if h%2==0:continue
            S=tuple(i for i in R if i!=h)+(h,)
            for a in permutations(S[:2]):
                r=tuple(a)+(h,)
                for b,c in dis(3):
                    z=prod(b[i] for i,j in enumerate(a) if j%2==0)
                    if z:data[tuple(u+decode(j)[0] for u,j in zip(b,r))]+=c*z*sg(r)
        return tidy(data)
def ordinary4(q):
    return monomial_basis(4,q-refdeg(4))
def inputs(q):
    return [(u,R) for u in range(q-refdeg(3)+1) for R in monomial_basis(3,q-u-refdeg(3))]
def trans3(u,R):
    # Alt fH where the last slot is formal. Translate the forbidden triple 012.
    res=defaultdict(int)
    for t in (1,3):
        for (a,b,c),v in markedH(R,t).items():
            # H antisymmetric in first two. At 012, use determinant /2
            y=v*(a-u)*(b-u)*(b-a)
            if y:res[t,c]+=y
    return tidy(res)
def contact4(u,R):
    P=defaultdict(int)
    for a,v in markedH(R,0).items():
        if a[0]<a[1]<a[2] and u not in a:
            b=tuple(sorted((u,)+a))
            P[b]+=v*sg((u,)+a)
    return tidy(P)
@cache
def T2(u,R):
    return tidy({(x,y):v*(1-2*u) for (t,x,y),v in markedH(R,2).items() if t==1-u})
@cache
def T1(u,R):
    P=defaultdict(int)
    for (t,x,y),v in markedH(R,1).items():
        if t==1-u:P[x,y]+=(1-2*u)*v
        if t==0 and x==1:P[u,y]+=v
    return tidy(P)
def diag_sym(l,D):
    for a in range((l-D)//2+1):
        b=l-D-a;z=defaultdict(int)
        for j in range(D+1):
            z[a+j]+=(-1)**j*comb(D,j);z[b+j]+=(-1)**j*comb(D,j)
        yield tidy(z)

def read(u,R,v):
    # times 4. v is coefficients indexed by x-degree.
    z=0
    for (i,j),a in T2(u,R).items():
        for x,w in v.items():
            t=5-x-i
            if t>=0:z+=49*a*comb(t+2,2)*w
    for (i,j),a in T1(u,R).items():
        t=4-i
        if t>=0:z-=28*a*comb(t+2,2)*v.get(0,0)
    return z
def affmat(rows,extra):
    labels=sorted({k for row in rows for k in row}) if rows else []
    return [[r.get(k,0) for r in rows]+[0]*extra for k in labels]
def formal(q):
    S=inputs(q);J=ordinary4(q)
    rows=[contact4(*z) for z in S]+[Jformal(R) for R in J]
    M=affmat(rows,0)
    C=affmat([trans3(*z) for z in S],len(J))
    return S,J,M,C
def test4():
    for l in range(0,8):
        S,J,M,C=formal(12-l)
        N=len(S)+len(J)
        def rank(m):return fmpz_mat(m).rank() if m else 0
        print('l=%d inputs'%l,len(S),len(J),'r(4,3,43)',rank(M),rank(C),rank(M+C),flush=True)
        for D in range(l-l%2,-1,-2):
            V=[[read(*z,v) for z in S]+[0]*len(J) for v in diag_sym(l,D)]
            print('  D',D,'rV',rank(V),'adds to 4,3,43',*[rank(T+V)-rank(T) for T in [M,C,M+C]],flush=True)
if __name__=='__main__':
    test4()
