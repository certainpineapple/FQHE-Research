"""Exact large-m characters for h=2 and h=3. Pure Python standard library.
V_j has spin j/2. A pair (a,b) denotes Sym^a V_b. No finite-size threshold
for the full theorem is assumed: evaluating at a small m is only formal.
"""
from dataclasses import dataclass
from itertools import product
from math import comb,prod
from fractions import Fraction
import argparse
import csv,sys

def partitions(n,ds):
    if n<0:return 0
    if not ds:return int(n==0)
    if ds==(1,):return 1
    if ds==(1,1):return n+1
    if ds==(1,2):return n//2+1
    if ds==(1,1,1):return comb(n+2,2)
    if ds==(1,1,2):
        u=n//2
        return (u+1)*(n+1-u)
    if ds==(1,2,3):return (n*n+6*n+12)//12
    raise ValueError(ds)

@dataclass(frozen=True)
class Branch:
    kind:str
    label:str
    factors:tuple
    copies:int=1
    def __post_init__(self):
        if any(b<0 for a,b in self.factors):
            raise ValueError("This parameter lies outside the range of the displayed representations.")
    @property
    def top(self):return sum(a*b for a,b in self.factors)
    @property
    def dim(self):return self.copies*prod(comb(b+a,a) for a,b in self.factors)
    def mult(self,j):
        """Multiplicity at twice-spin j, weight difference at j and j+2."""
        delta=self.top-j
        if j<0 or delta<0 or delta%2:return 0
        n=delta//2
        ds=tuple(sorted(u for a,b in self.factors for u in range(1,a+1)))
        shifts=[b+u for a,b in self.factors for u in range(1,a+1)]
        def difference(t):return partitions(t,ds)-partitions(t-1,ds)
        return self.copies*sum((-1)**sum(mask)*difference(n-sum(i*k for i,k in zip(mask,shifts)))
            for mask in product((0,1),repeat=len(shifts)))

def branches(h,m):
    if h not in (2,3):raise ValueError(h)
    for r in range(h+1):
        for p in range(h-r+1):
            for q in range(h-r-p+1):
                l=h-p-q-r
                V=tuple((a,b)for a,b in [(p,m-2-r-p),(q,m-q),(l,m+2-r-l),(r,m-p-l-3*r)] if a)
                if not r:
                    occ=(m-2-p,m-q,m+2-l)
                    label='CF holes '+str((p,q,l))+' occ '+str(occ)
                else:label='p0,p1,p2,X '+str((p,q,l,r))
                yield Branch('CF' if not r else 'X',label,V)
    if h==2:
        yield Branch('U','U',((1,2*m-6),))
        yield Branch('V','V',((1,2*m-8),))
    else:
        for k,tab in [('U',((-4,-7),(-2,-7),(0,-7),(-4,-7))),
                      ('V',((-5,-10),(-1,-8),(-1,-10),(-7,-12)))]:
            for c,(i,j) in zip(('0','1','2','X'),tab):
                yield Branch(k,k+' + '+c,((1,m+i),(1,2*m+j)))
        for n,w in zip((9,11,13,15),(1,2,2,1)):
            yield Branch('triple','supplement 3m-'+str(n),((1,3*m-n),),w)

def dimension(h,m):
    if h==2:return 8*m*m-12*m+4
    if h==3:return (32*m**3-96*m*m+130*m)//3-56
    raise ValueError(h)

def spin_table(h,m,twice=None,detail=False):
    br=list(branches(h,m))
    names=('CF','X','U','V','triple')[:4+(h==3)]
    top_branch=next(i for i,b in enumerate(br) if b.kind=='CF' and b.label.startswith('CF holes '+str((0,0,h))))
    yield ['L','2L','multiplets','ordinary_CF','extra','states','top_only','other_ordinary_CF']+([b.label for b in br] if detail else list(names[1:]))
    top=max(b.top for b in br)
    for j in (range(top,-1,-2) if twice is None else [twice]):
        v=[b.mult(j)for b in br]
        groups=[sum(a for b,a in zip(br,v)if b.kind==name)for name in names]
        yield [str(Fraction(j,2)),j,sum(v),groups[0],sum(groups[1:]),(j+1)*sum(v),v[top_branch],groups[0]-v[top_branch]]+(v if detail else groups[1:])

def check():
    for h in (2,3):
        for m in (12,13,18,33,60,101,102):
            b=list(branches(h,m))
            assert sum(x.dim for x in b)==dimension(h,m)
            assert sum(x.dim for x in b if x.kind=='CF')==comb(3*m,h)
            rows=list(spin_table(h,m,detail=True))[1:]
            assert all(min(row[2:])>=0 for row in rows)
            assert sum(row[5] for row in rows)==dimension(h,m)
            assert all(row[2]==row[3]+row[4] and row[3]==row[6]+row[7] for row in rows)
            assert sum((row[1]+1)*row[6] for row in rows)==comb(m+2,h)
            assert all(sum((row[1]+1)*row[8+i] for row in rows)==x.dim for i,x in enumerate(b))
        print('h =',h,'passed')
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('h',type=int,choices=(2,3),nargs='?')
    parser.add_argument('m',type=int,nargs='?')
    parser.add_argument('--L',type=Fraction,help='spin L (examples 7, 17/2)')
    parser.add_argument('--all',action='store_true',help='print all spins as CSV')
    parser.add_argument('--detail',action='store_true',help='show individual branches')
    parser.add_argument('--check',action='store_true')
    a=parser.parse_args()
    if a.check:
        check()
        sys.exit()
    if a.h is None or a.m is None: parser.error('supply h and m or use --check')
    if a.L is not None and (a.L<0 or (2*a.L).denominator!=1):parser.error('L must be an integer or a positive half integer')
    h,m=a.h,a.m
    print("Large-m formula. The first applicable m is not specified.",file=sys.stderr)
    if a.all or a.L is not None:
        writer=csv.writer(sys.stdout,lineterminator='\n')
        writer.writerows(spin_table(h,m,None if a.L is None else int(2*a.L),a.detail))
    else:
        br=list(branches(h,m))
        N=3*m-h
        print('h =',h,'m =',m,'N =',N,'F =',2*(N-1)+m-3)
        print('Z =',dimension(h,m),'CF =',comb(3*m,h),'extra =',dimension(h,m)-comb(3*m,h))
        print('top_only =',comb(m+2,h),'other_ordinary_CF =',comb(3*m,h)-comb(m+2,h))
        if a.detail:
            for x in br:print(x.label,'dimension',x.dim,'copies',x.copies,'Sym factors',x.factors)
