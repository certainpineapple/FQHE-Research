"""Compare the full two sides of (31) modulo (27), over Q.
Left side: directly expanded Slater coefficients and dual Jacobi-Trudi.
Right side: column expansion of the differential determinant, including its sign.
All coefficients stored on products of elementary symmetric polynomials.
"""
from collections import defaultdict
from functools import cache
from itertools import product,permutations
from math import prod
from orbital_check import all_amps
from quotient import parts,add,mul,rank

def inversions(p):
    return (-1)**sum(u>v for i,u in enumerate(p) for v in p[i+1:])

def remove0(p):
    return tuple(sorted((t for t in p if t),reverse=True))

def check(amps,n,a):
    b=n-a
    s=n-1
    cut=n+a-1
    central=amps[tuple(range(s,2*s+1))]
    den=prod(2*j-2*n-1 for j in range(1,s+1))
    @cache
    def elem(i,side):
        if i<0:return {}
        if i==0:return {():1}
        if side=='X' or side=='V':
            cap=a if side=='X' else s
            return {(i,):1} if i<=cap else {}
        if i>b and side=='Y':return {}
        D={}
        for k in range(i+1):add(D,mul(elem(k,'V'),elem(i-k,'V')))
        return D
    @cache
    def schur(p,side):
        if not p:return {():1}
        L=p[0]
        c=[sum(t>j for t in p) for j in range(L)]
        A={}
        for u in permutations(range(L)):
            f={():inversions(u)}
            for i,k in enumerate(u):
                f=mul(f,elem(c[i]-i+k,side))
                if not f:break
            add(A,f)
        return A
    errors=defaultdict(dict)
    for w,t in amps.items():
        if w[a-1]>=cut or w[a]<cut:continue
        L=remove0(s+i-x for i,x in enumerate(w[:a]))
        H=remove0(x-2*s+i for i,x in enumerate(reversed(w[a:])))
        assert sum(L)==sum(H)
        for u,c in schur(L,'X').items():
            add(errors[u],{v:den*t*c*d for v,d in schur(H,'Y').items()})
    for p in product(range(a+1),repeat=s):
        e=[s-1-j+k for j,k in enumerate(p)]
        if len(set(e))!=s:continue
        lam=remove0(x-s+1+j for j,x in enumerate(sorted(e,reverse=True)))
        val=central*(-1)**sum(p)*inversions([-x for x in e])*prod(2*j-2*n+1+k for j,k in enumerate(p))
        add(errors[remove0(p)],{v:-val*d for v,d in schur(lam,'V').items()})
    count=0
    for h in range(a*s+1):
        rows={p:i for i,p in enumerate(parts(h,s,h))}
        relations=[mul(elem(k,'square'),{p:1}) for k in range(b+1,min(2*s,h)+1) for p in parts(h-k,s,h-k)]
        diff=[D for u,D in errors.items() if sum(u)==h]
        assert all(sum(p)==h for D in diff for p in D)
        assert rank(relations,rows)==rank(relations+diff,rows),(a,b,h)
        count+=len(diff)
    print('a b',a,b,'all degrees 0 to',a*s,'X coefficient vectors',count,'identity OK',flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    for n in range(2,8):
        A=all_amps(3,n)
        for a in range(1,n):
            if n==7 and a>3:continue
            check(A,n,a)
