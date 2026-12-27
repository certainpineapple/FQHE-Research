"""Six-particle polar coefficient relations for p=4,3.

Load the precomputed relations with only the Python standard library.
The output tests use exact labelled-monomial coefficients, sorted by exponent.
Rotations are required to turn a test at one pole into the full parent Hamiltonian.
"""
from pathlib import Path
from math import prod,comb,factorial,gcd
from collections import Counter
from fractions import Fraction
from functools import cache
import sys,gzip,json
root=Path(__file__).resolve().parent
def loc(kind,p):
 if p not in (3,4):raise ValueError('precomputed coefficient files are supplied for p=3 or 4')
 return root/f'{kind}_p{p}_t{15*p-1}.json.gz'
def powers(total,cap,k,gap,lo=0):
 if not k:
  if total==0:yield ()
  return
 start=max(lo,total-(k-1)*cap+gap*comb(k-1,2))
 stop=min(cap-(k-1)*gap,(total-gap*comb(k,2))//k)
 for i in range(start,stop+1):
  for tail in powers(total-i,cap,k-1,gap,i+gap):yield (i,)+tail
def flux(p,n):
 if n<3 or int(n)!=n:raise ValueError('n is an integer >=3')
 return p*(3*n-1)+n-3
def norm2(a,F):
 """Squared norm of the distinct signed/unsigned monomial orbit on the unit sphere,
 for single-particle normalization ||z^j||^2=1/C(F,j)."""
 return Fraction(factorial(6),prod(factorial(x)for x in Counter(a).values())*prod(comb(F,j)for j in a))
@cache
def data(p):
 obj=json.loads(gzip.decompress(loc('relations',p).read_bytes()))
 keys=tuple(map(tuple,obj['pivot_exponents']))
 rel={tuple(a):(d,tuple(t))for a,d,t in obj['rows']}
 return keys,rel
def equations(p,n):
 """Yield (a,d,h). Test d*c[a] - sum(h[i]*c[pivot[i]]) = 0.
 The pivot tuple is data(p)[0]. Empty h means that the tested coordinate is zero."""
 F=flux(p,n)
 keys,rel=data(p)
 piv=set(keys)
 for a in powers(15*p-1,F,6,1-p%2):
  if a not in piv:
   d,h=rel.get(a,(1,()))
   yield a,d,h
def violations(p,n,coefficients):
 """Input: mapping of sorted exponent tuples to exact monomial coefficients.
 A missing coefficient means zero. Return nonzero residuals at the chosen pole."""
 F=flux(p,n)
 for a in coefficients:
  if not(len(a)==6 and sum(a)==15*p-1 and tuple(sorted(a))==a and a[0]>=0 and a[-1]<=F and (p%2 or len(set(a))==6)):
   raise ValueError('invalid exponent tuple: '+str(a))
 ref=[coefficients.get(k,0)for k in data(p)[0]]
 for a,d,h in equations(p,n):
  v=d*coefficients.get(a,0)-sum(x*y for x,y in zip(h,ref))
  if v:yield a,v
def make(p):
 # The certificates are recomputed with exact rational matrix arithmetic.
 from flint import nmod_mat,fmpz_mat
 inp=json.loads(gzip.decompress(loc('allowed',p).read_bytes()))
 assert inp['indices_0based']==list(range(49))
 labels,vals=zip(*inp['rows'])
 A=nmod_mat([[v%65521 for v in row]for row in vals],65521).transpose()
 W,r=A.rref()
 assert r==49
 I=[next(i for i,z in enumerate(row)if z)for row in W.tolist()[:r]]
 keys=[labels[i]for i in I]
 C=fmpz_mat(list(vals))
 U=fmpz_mat([vals[i]for i in I])
 assert U.det()
 V,d=(C*U.inv()).numer_denom()
 assert V*U==C*d
 out=[]
 for i,row in enumerate(V.tolist()):
  if i in I:continue
  den=int(d);row=list(map(int,row));g=gcd(den,*row)
  den//=g;row=[x//g for x in row]
  if den<0:den=-den;row=[-x for x in row]
  assert den>0
  out.append([labels[i],den,row])
 data0={'p':p,'k':6,'t':15*p-1,
 'notation':'For each [a,d,h], impose d*c[a]=sum_i h[i]*c[pivot_exponents[i]]. All other nonpivot coordinates vanish. Use coefficients of single labelled monomials.',
 'pivot_exponents':keys,'rows':out}
 payload=(json.dumps(data0,separators=(',',':'))+'\n').encode()
 path=loc('relations',p)
 if not path.exists():path.write_bytes(gzip.compress(payload,mtime=0))
 assert gzip.decompress(path.read_bytes())==payload
 data.cache_clear()
 piv,rr=data(p)
 assert piv==tuple(map(tuple,keys)) and len(rr)==len(labels)-49
 assert all(max(a)<=flux(p,3) for a in list(rr)+list(piv))
 for n in (3,4,5,6):
  num=sum(1 for _ in equations(p,n))
  expect=({3:[4445,5295,5378,5378],4:[4869,5371,5378,5378]})[p][n-3]
  assert num==expect
 support={tuple(a):v[0]for a,v in zip(labels,vals)}
 assert not any(violations(p,3,support))
 key=next(iter(rr))
 support[key]+=1
 assert list(violations(p,3,support))==[(key,rr[key][0])]
 print('Coefficient tests p=',p,'pivots',len(piv),'dependent',len(rr),'max digits',
       max(len(str(abs(x)))for a,d,v in out for x in [d,*v]),flush=True)
if __name__=='__main__':
 assert __debug__
 for p in (4,3):make(p)
