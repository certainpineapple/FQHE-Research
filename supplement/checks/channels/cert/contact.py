"""Exact highest-weight contact coefficients. Only the Python standard library is needed.
Use --help. Input rows are raw Slater coefficient functionals, not normalized kets.
"""
from math import comb,gcd,factorial,prod
from pathlib import Path
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
import sys,json,argparse,gzip
HERE=Path(__file__).resolve().parent
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)

def raw_row(k,m,i,file=HERE/'rows129.json',F=None):
 file=Path(file)
 op=gzip.open if file.suffix=='.gz' else open
 with op(file,'rt',encoding='utf-8')as fp:records=json.load(fp)
 for rec in records:
  if (rec['k'],rec['m'])==(k,m):
   if 'pivots' in rec:
    if F is None:raise ValueError('old_rows requires the flux F')
    if k*F-rec['pole']<m:raise ValueError('this spin does not cross the requested pole slice')
    rows=[r for r in rec['rows']if r[0][-1]<=F]
    if not 1<=i<=len(rows):raise IndexError(f'row must be 1..{len(rows)}')
    b,w,z=rows[i-1]
    out={tuple(b):w}
    for j,v in z:
     a=tuple(rec['pivots'][j])
     if a[-1]<=F:out[a]=v
    return out
   if not 1<=i<=len(rec['num']):raise IndexError(f"row must be 1..{len(rec['num'])}")
   return {tuple(g):a for g,a in zip(rec['G'],rec['num'][i-1])if a}
 raise KeyError((k,m))
def transpose_step(L,F,op):
 """Row L times U (raises ket degree) or D (lowers ket degree)."""
 out={}
 for b,u in L.items():
  for j,x in enumerate(b):
   if op=='U':
    if not x or j and x==b[j-1]+1:continue
    a=b[:j]+(x-1,)+b[j+1:];v=F-x+1
   elif op=='D':
    if x==F or j+1<len(b)and x+1==b[j+1]:continue
    a=b[:j]+(x+1,)+b[j+1:];v=x+1
   else:raise ValueError('op')
   out[a]=out.get(a,0)+v*u
 return {b:u for b,u in out.items()if u}
def project(L,k,m,F):
 """Return d and scale with L E_F=d/scale. No fraction operations in the recurrence."""
 if 2*m>k*F:return {},Fraction(1)
 assert all(len(b)==k and tuple(sorted(set(b)))==b and b[0]>=0 and sum(b)==m for b in L)
 rows=[{a:v for a,v in L.items() if a[-1]<=F and v}]
 while rows[-1] and len(rows)<=m-comb(k,2):
  u=transpose_step(rows[-1],F,'U')
  if not u:break
  rows.append(u)
 j2=k*F-2*m
 scale=1;d=rows.pop()
 while rows:
  r=len(rows)
  scale*=r*(j2+1+r)
  low=transpose_step(d,F,'D')
  d=rows.pop()
  d={b:u*scale for b,u in d.items()}
  for b,u in low.items():d[b]=d.get(b,0)-u
  d={b:u for b,u in d.items()if u}
 if not d:return {},Fraction(1)
 g=gcd(*d.values())
 if d[min(d)]<0:g=-g
 d={b:u//g for b,u in d.items()}
 assert not transpose_step(d,F,'U')
 return d,Fraction(scale,g)
def norm2(d,k,F):
 # squared norm of the sphere Riesz dual
 c=[comb(F,j)for j in range(F+1)]
 return Fraction(sum(v*v*prod(c[j]for j in b)for b,v in d.items()),factorial(k))
def save(path,k,m,F,N,d,scale,H):
 j2=k*F-2*m
 a={'k':k,'m':m,'F':F,'N':N,'2J':j2,'scale':str(scale),
    'Z':str(H),'contact_prefactor_squared':str(comb(N,k)*(j2+1)/H if H else 0),
    'rows':[[*b,v]for b,v in sorted(d.items())]}
 fn=gzip.open if path.suffix=='.gz' else open
 with fn(path,'wt',encoding='utf-8')as f:json.dump(a,f,separators=(',',':'))
def self_test():
 for F in [3,5,16,23]:
  k=4;m=6;L=raw_row(k,m,1)
  d,s=project(L,k,m,F)
  assert d=={(0,1,2,3):1} and s==1 and norm2(d,k,F)==Fraction(comb(F,1)*comb(F,2)*comb(F,3),24)
 for k,m,F in [(5,14,6),(5,15,7),(6,25,9),(6,26,10),(7,39,12),(8,55,15),(9,72,16)]:
  L=raw_row(k,m,1);d,s=project(L,k,m,F)
  if d:
   assert project(d,k,m,F)==(d,Fraction(1))
  for j in range(4):
   if k>7:break
   B=[a for a in combinations(range(F+1),k)if sum(a)==m]
   if not B:continue
   a=B[j%len(B)]
   z,scale=project({a:1},k,m,F)
   # E is self-adjoint in metric G. (L E) G^{-1} e_a = L G^{-1}(e_a E)^t
   c=lambda b:prod(comb(F,i)for i in b)
   assert Fraction(d.get(a,0)*c(a),s)==Fraction(sum(u*c(b)*z.get(b,0)for b,u in L.items()if b[-1]<=F),scale)
  print('contact',k,m,F,len(d),'ok')
 print('PASS: exact dual ladder identity, metric and projector normalization')
def main():
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument('args',metavar='integer',type=int,nargs='*',help='k m row-number F [N], row numbers start at one')
 p.add_argument('--file',type=Path,default=HERE/'rows129.json')
 p.add_argument('--out',type=Path,help='write JSON or JSON.gz with the complete differential operator')
 p.add_argument('--test',action='store_true')
 p.add_argument('--brief',action='store_true',help='display sizes and perform exact normalization checks')
 o=p.parse_args()
 if o.test:return self_test()
 if len(o.args) not in (4,5):p.error('expected k m row F [N]')
 k,m,i,F=o.args[:4]
 N=o.args[4] if len(o.args)==5 else k
 L=raw_row(k,m,i,o.file,F)
 d,s=project(L,k,m,F);Z=norm2(d,k,F)
 print('k m row F N',k,m,i,F,N,'2J',k*F-2*m,'terms',len(d))
 if not d: print('zero functional');return
 if o.brief:
  z=sum(u*d.get(b,0)*prod(comb(F,j)for j in b)for b,u in L.items()if b[-1]<=F)
  if z*s!=factorial(k)*Z:raise ArithmeticError('metric check failed')
  print('PASS: Riesz identity, numerator bits',Z.numerator.bit_length())
  if not o.out:return
 if o.out:
  save(o.out,k,m,F,N,d,s,Z)
  print('saved',o.out,'Z numerator bits',Z.numerator.bit_length())
 else:
  print('Z',Z,'prefactor^2',comb(N,k)*(k*F-2*m+1)/Z)
  for b,v in sorted(d.items())[:12]:print(b,v)
  if len(d)>12:print('Use --out for all coefficients.')
if __name__=='__main__':main()
