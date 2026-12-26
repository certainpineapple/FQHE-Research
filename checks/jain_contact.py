"""Exact checks of the four spherical contact operators. Python 3.10+, standard library.
Run python checks/jain_contact.py --out DIR 11 16 21 to also export coefficients.
The tables act on antisymmetric amplitudes, with ordered divided derivatives.
"""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial as fac, prod, comb, lcm
from pathlib import Path
from csv import writer

if not __debug__:
    raise ValueError("Run with assertions enabled")
def key(s):return tuple(map(int,s))
C={3:{key("012"):1},
   4:{key("0145"):1,key("0235"):-2,key("1234"):10},
   5:{key(b):v for b,v in zip("01478 01568 02378 02468 02567 03458 03467 12368 12458 12467 13457 23456".split(),
                               [2,-4,-4,3,16,2,-24,16,-24,-32,128,-448])}}
L={(0,1,5,6,10,11):49, (0,1,4,7,10,11):283, (0,1,4,7,9,12):-20}
degree={3:3,4:10,5:20,6:33}
def parity(x):
    return (-1)**sum(a>b for a,b in combinations(x,2))

def pair_coefficient(a):
    if not a:return 1
    return sum((-1)**(j+1+a[0])*comb(11,a[0])*pair_coefficient(a[1:j]+a[j+1:])
               for j in range(1,len(a)) if a[0]+a[j]==11)

def clean(x):return {a:b for a,b in x.items() if b}

def expand(k):
    # Re-expand the original relative polynomials from their difference factors.
    base={a:parity(a) for a in permutations(range(k))}
    if k==3:return {tuple(range(k)):1}
    out=defaultdict(int)
    for i,j in combinations(range(k),2):
        if k==4 and i!=0:continue
        other=sorted(set(range(k))-{i,j})
        v=base
        for a,b in list(combinations(other,2))*2+[(i,j)]*(2 if k==4 else 4):
            u=defaultdict(int)
            for x,w in v.items():
                for axis,sgn in ((b,1),(a,-1)):
                    y=list(x);y[axis]+=1
                    u[tuple(y)]+=sgn*w
            v=clean(u)
        for x,w in v.items():
            if all(a<b for a,b in zip(x,x[1:])):out[x]+=w
    return {x:Q(w,2) for x,w in clean(out).items()}

def alpha_list(k,t,N_phi,lo=0):
    if not k:
        if not t: yield ()
        return
    if t<k*lo+k*(k-1)//2 or t>k*N_phi-k*(k-1)//2:return
    for a in range(lo,min(N_phi,(t-k*(k-1)//2)//k)+1):
        for x in alpha_list(k-1,t-a,N_phi,a+1):
            yield (a,)+x

@lru_cache(maxsize=150000)
def g(N_phi,a):return Q(fac(len(a)),prod(comb(N_phi,i) for i in a))
def su2(v,N_phi,lower):
    # Matrices acting on unnormalized determinants. The entries are integers.
    u=defaultdict(int)
    for a,z in v.items():
        for i,r in enumerate(a):
            if lower:
                if r==N_phi or (i+1<len(a) and r+1==a[i+1]):continue
                b=a[:i]+(r+1,)+a[i+1:];u[b]+=(N_phi-r)*z
            else:
                if not r or (i and r-1==a[i-1]):continue
                b=a[:i]+(r-1,)+a[i+1:];u[b]+=r*z
    return clean(u)

def addmul(out,A,t):
    for x,y in A.items():out[x]+=t*y

def closed_formula(N_phi):
    # For r=sum(gamma) accumulate [x^(alpha-gamma)] of (sum partial)^r.
    # Sort the coefficient index with its sign, skip repeated indices.
    rows=[defaultdict(int) for _ in range(19)]
    for a,w in L.items():
        if a[-1]>N_phi:continue
        for b in product(*(range(i+1) for i in a)):
            if len(set(b))<6:continue
            r=33-sum(b)
            rows[r][tuple(sorted(b))]+=w*parity(b)*prod(comb(N_phi-u,i-u) for i,u in zip(a,b))
    # Apply the transpose of sum partial as a Horner evaluation, from r=18 to 0.
    out={}
    for r in reversed(range(19)):
        v=defaultdict(Q)
        scale=Q((-1)**r,prod(6*N_phi-64+j for j in range(r)))
        addmul(v,rows[r],scale)
        for a,y in out.items():
            for i,t in enumerate(a):
                if t==N_phi or (i<5 and t+1==a[i+1]):continue
                v[a[:i]+(t+1,)+a[i+1:]]+=(t+1)*y
        out=clean(v)
    return out

def riesz_projection(N_phi):
    # Independent vector-side calculation in the degree-33 Slater basis.
    v={a:Q(w)/g(N_phi,a) for a,w in L.items() if a[-1]<=N_phi}
    row=defaultdict(Q)
    h=Q(1)
    for r in range(19):
        term=v
        for _ in range(r):term=su2(term,N_phi,True)
        addmul(row,term,h)
        v=su2(v,N_phi,False)
        h/=-((r+1)*(6*N_phi-64+r))
    return clean(row)

def test(N_phi,k,file):
    m=degree[k]; twoJ=k*N_phi-2*m
    if twoJ<0:return
    if k<6:
        if any(max(a)>N_phi for a in C[k]):return
        ket=C[k]
        d={a:g(N_phi,a)*z for a,z in ket.items()}
    else:
        if N_phi<11:return
        d=closed_formula(N_phi); ket=riesz_projection(N_phi)
        assert d=={a:g(N_phi,a)*z for a,z in ket.items()}
        def raw(v):return sum(L.get(a,0)*z for a,z in v.items())
        star=clean({a:pair_coefficient(a) for a in alpha_list(6,33,11)})
        assert not su2(star,N_phi,False)
        assert raw(star)==sum(d.get(a,0)*x for a,x in star.items())==-778272
        b=(0,1,4,6,10,11)
        test_vec=su2({b:1},N_phi,True)
        assert raw(test_vec)==49*(N_phi-4)+283*(N_phi-6)
        assert sum(d.get(a,0)*z for a,z in test_vec.items())==0
    assert ket and not su2(ket,N_phi,False)
    states=list(alpha_list(k,m,N_phi))
    assert set(d)<=set(states)
    for a in alpha_list(k,m-1,N_phi):
        v=su2({a:1},N_phi,True)
        assert sum(d.get(i,0)*x for i,x in v.items())==0
    Z=sum(z*z/g(N_phi,a) for a,z in d.items())
    assert Z==sum(g(N_phi,a)*z*z for a,z in ket.items())>0
    if k==6:assert Z==raw(ket)
    if file:
        for a in states:file.writerow([N_phi,k,m,twoJ," ".join(map(str,a)),str(d.get(a,0)),str(Z)])
    # Full descendant chain, unnormalized L_-^s/s! and diagonal sphere moments.
    scale=lcm(*(Q(z).denominator for z in ket.values()))
    v={a:int(z*scale) for a,z in ket.items()}
    for s in range(twoJ+1):
        moment=Q((twoJ+1)*fac(s)*fac(twoJ-s),fac(twoJ+1))
        assert all(sum(a)==m+s for a in v)
        assert sum(g(N_phi,a)*z*z for a,z in v.items())*moment==Z*scale**2
        r=su2(v,N_phi,True)
        assert all(z%(s+1)==0 for z in r.values())
        v={a:z//(s+1) for a,z in r.items()}
    assert not v
    print(f'N_phi={N_phi:2}, k={k}, m={m:2}, 2J={twoJ:2}, ordered terms={len(d):3}/{len(states):3}, Z={Z}',flush=True)

def main():
    args=ArgumentParser()
    args.add_argument('flux',nargs='*',type=int,default=[6,11,12,16,21,26])
    args.add_argument('--out',type=Path)
    p=args.parse_args()
    if p.out:p.out.mkdir(exist_ok=True,parents=True)
    for k in C:assert C[k]==expand(k)
    print('Three relative polynomial expansions checked.')
    for N_phi in p.flux:
        if N_phi<0:raise ValueError('Negative flux')
        stream=None
        try:
            if p.out:
                stream=(p.out/f'derivatives_F{N_phi}.tsv').open('w',newline='',encoding='utf8')
                f=writer(stream,delimiter='\t')
                f.writerow(['N_phi','k','m','2J','ordered alpha','coefficient of divided derivative','Z'])
            for k in range(3,7):test(N_phi,k,f if stream else None)
        finally:
            if stream:stream.close()
    print('All exact checks passed.')
if __name__=='__main__':main()
