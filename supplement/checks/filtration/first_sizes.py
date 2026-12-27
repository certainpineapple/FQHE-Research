"""Check the four north channels and the N=2,4 exceptional ordinary images.
All matrices here are small and exact. No results of electronic diagonalization are used."""
from penalty import *
from pathlib import Path
import json
def an(k,S,lo=0):
    if not k:
        if S==0:yield ()
        return
    for head in range(lo,(S-k*(k-1)//2)//k+1):
        for t in an(k-1,S-head,head+1):yield (head,)+t
def contact(k,S):
    C=list(an(k,S))
    index={A:i for i,A in enumerate(C)}
    R=[]
    for A in an(k,S-1):
        row=[0]*len(C)
        for i in range(k):
            B=A[:i]+(A[i]+1,)+A[i+1:]
            if B in index:row[index[B]]=A[i]+1
        if any(row):R.append(row)
    by_j=[(0,len(C)),(1,len(C)-(fmpz_mat(R).rank() if R else 0))]
    for j in range(3,min(k,5)+1):
        P=CHANNELS[j]
        D=sum(next(iter(P)))
        for rest in an(k-j,S-D):
            row=[0]*len(C)
            for B,v in P.items():
                A=B+rest
                H=tuple(sorted(A))
                if H in index:row[index[H]]+=v*sg(A)
            if any(row):R.append(row)
        by_j.append((j,len(C)-(fmpz_mat(R).rank() if R else 0)))
    assert by_j[-1][1]==0,(k,S,by_j)
    return by_j
def tiny(n):
    o=[(l,i) for l in range(2) for i in range(n+2*l)]
    N=2*n;F=5*n-3;P=4*n-2
    def d(l,i):return i-l
    @cache
    def coef(J):
        if min(J)<0:return 0
        return blocks(N).get(tuple(sorted(J)),0)
    def a(I,R):
        val=0
        for H in permutations(I):
            J=[x-d(*o[i]) for x,i in zip(R,H)]
            b=coef(tuple(J))*sg(H)
            for (l,r),j in zip(map(o.__getitem__,H),J):
                if l:b*=(n+1)*j-P*r
            val+=b
        return val
    weights=[]
    for L in range(0,n+3):
        A=[I for I in combinations(range(len(o)),N) if sum(d(*o[i]) for i in I)==n*(n-1)-L]
        B=[R for R in combinations(range(F+1),N) if sum(R)==n*F-L]
        rank=fmpz_mat([[a(I,R) for I in A] for R in B]).rank() if A and B else 0
        weights.append(rank)
    mult=[u-v for u,v in zip(weights,weights[1:])]
    assert sum((2*l+1)*v for l,v in enumerate(mult))==[0,3,11][n]
    return weights,mult
def run():
    A={}
    for k,d in [(3,5),(4,12),(5,21),(6,33)]:
        R={i:contact(k,i) for i in range(k*(k-1)//2,d)}
        A[k]=R
        print(k,[(i,t[-2:]) for i,t in R.items() if t[-2][1]],flush=True)
    B={n:tiny(n) for n in (1,2)}
    print(B)
    Path('cert/first_sizes.json').write_text(json.dumps(dict(test=A,ordinary=B),indent=1),encoding='utf8')
if __name__=='__main__':run()
