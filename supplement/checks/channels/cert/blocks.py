"""Evaluate exact rational entries of the unaveraged Gram form and its Haar-averaged multiplicity block.
Rows are Slater labels. See README.md for frame conventions. No dense full-space diagonalization.
"""
import argparse,sys,json,gzip,math
from pathlib import Path
from decimal import Decimal,localcontext
from itertools import combinations
from math import comb,factorial,prod,gcd,lcm
from fractions import Fraction
from flint import fmpz_mat,fmpq_mat,fmpq
from grams import read,loadgram,here
from contact import project
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)

def labels(k,t,F,lo=0):
 if k==0:
  if t==0:yield ()
  return
 for i in range(max(lo,t-(k-1)*F+comb(k-1,2)),min(F-k+1,(t-comb(k,2))//k)+1):
  for u in labels(k-1,t-i,F,i+1):yield (i,)+u

def cw(b,F):return prod(comb(F,i)for i in b)
def primitive(h):
 g=gcd(*h.values())
 if not g:raise ValueError('zero column')
 return {b:v//g for b,v in h.items()if v},g
def highest(b,F):
 k=len(b);m=sum(b)
 if tuple(sorted(set(b)))!=b or not 0<=b[0]<=b[-1]<=F:raise ValueError('bad Slater label')
 d,s=project({b:1},k,m,F)
 if not d:return {},Fraction(1)
 # h = factor * E e_b
 h,g=primitive({a:v*cw(a,F)for a,v in d.items()})
 return h,Fraction(s*cw(b,F),g)
def derivative(h):
 out={}
 for b,v in h.items():
  for j,a in enumerate(b):
   if a==0 or j and b[j-1]+1==a:continue
   u=b[:j]+(a-1,)+b[j+1:];out[u]=out.get(u,0)+a*v
 return {u:x for u,x in out.items()if x}
def divided(h,j,F):
 for u in range(1,j+1):
  y={}
  for b,v in h.items():
   for i,x in enumerate(b):
    if x==F or i+1<len(b) and b[i+1]==x+1:continue
    a=b[:i]+(x+1,)+b[i+1:]
    y[a]=y.get(a,0)+(F-x)*v
  assert all(x%u==0 for x in y.values())
  h={b:v//u for b,v in y.items()if v}
 return h
def rational(x):
 if isinstance(x,Fraction):return fmpq(x.numerator,x.denominator)
 return fmpq(x)
def number(z):
 return Decimal(int(z.numerator))/Decimal(int(z.denominator))
def factor_gram(H,k,F):
 C=sorted(set().union(*H))
 D=[cw(b,F)for b in C];scale=lcm(*D)
 G=fmpz_mat(len(H),len(H))
 for i in range(0,len(C),1000):
  A=[[h.get(b,0)for h in H]for b in C[i:i+1000]]
  V=[[a*(scale//d)for a in col]for col,d in zip(A,D[i:i+1000])]
  G+=fmpz_mat(A).transpose()*fmpz_mat(V)
 return fmpq_mat(G)*fmpq(factorial(k),scale)

class ExactBlock:
 def __init__(self,k,F,m,directory=here):
  self.k=k;self.F=F;self.m=m
  t={9:72,10:95}[k]
  if not comb(k,2)<=m<=min(t,k*F-t):raise ValueError("this block does not pass through the pole slice")
  self.j=t-m;self.j2=k*F-2*m;self.t=t
  self.B,self.Y=read(k,directory);self.G=loadgram(k,directory)
 def forms(self,H):
  # H is any list of real highest-weight columns in the raw integer alternant basis.
  k,F,m,j,j2=self.k,self.F,self.m,self.j,self.j2
  if any(not h or derivative(h) or any(len(b)!=k or sum(b)!=m or b[-1]>F or b[0]<0 or tuple(sorted(set(b)))!=b for b in h) for h in H):
   raise ValueError('require nonzero physical integer highest-weight columns')
  g=factor_gram(H,k,F)
  R=[divided(h,j,F)for h in H]
  assert factor_gram(R,k,F)==g*comb(j2,j)
  C=sorted(set().union(*R))
  A=fmpz_mat([[h.get(b,0)for h in R]for b in C])
  S=A.transpose()*A
  P=fmpz_mat(self.G.nrows(),len(H))
  for i in range(0,len(self.B),1024):
   V=fmpz_mat([[h.get(b,0)for h in R]for b in self.B[i:i+1024]])
   P+=fmpz_mat(self.Y[i:i+1024].tolist()).transpose()*V
  X=self.G.solve(P)
  assert fmpq_mat(self.G)*X==fmpq_mat(P)
  B=(fmpq_mat(S)-fmpq_mat(P).transpose()*X)*fmpq(factorial(k),(j2+1)*comb(j2,j))
  assert B.transpose()==B and all(B[i,i]>=0 for i in range(len(H)))
  return g,B
 def frame(self,cols):
  # Hp_i = E e_i = h_i/factor_i, frame_i = Hp_i/sqrt(g_i).
  sets=[highest(b,self.F)for b in cols]
  J=[j for j,(h,s) in enumerate(sets) if h]
  G=fmpq_mat(len(cols),len(cols));B=fmpq_mat(len(cols),len(cols))
  if J:
   g,b=self.forms([sets[j][0]for j in J])
   for n,i in enumerate(J):
    for r,j in enumerate(J):
     q=rational(sets[i][1]*sets[j][1])
     G[i,j]=g[n,r]/q;B[i,j]=b[n,r]/q
  diag=[fmpq(factorial(self.k),cw(a,self.F))for a in cols]
  return diag,G,B

def format_entry(B,D,i,j):
 with localcontext() as c:
  c.prec=22
  return format(number(B[i,j])/(number(D[i])*number(D[j])).sqrt(),'.12E') if B[i,j] else '0'
def sample(k,F,m):
 B=list(labels(k,m,F))
 if not B:raise ValueError("empty degree")
 n=len(B)
 return [B[i]for i in sorted({n//5,n//2})]
def data(k,F,m,cols=None):
 if not cols:cols=sample(k,F,m)
 if any(len(b)!=k or sum(b)!=m for b in cols):raise ValueError('k and m mismatch')
 blk=ExactBlock(k,F,m)
 d,G,B=blk.frame(cols)
 mat=lambda A:[[str(z)for z in line]for line in A.tolist()]
 out=dict(k=k,F=F,m=m,t=blk.t,twice_J=blk.j2,labels=cols,slater_metric=list(map(str,d)),projected_metric=mat(G),form=mat(B))
 print('k F m',k,F,m,'2J',blk.j2,'labels',cols,flush=True)
 print('frame entries',[[format_entry(B,d,i,j)for j in range(len(d))] for i in range(len(d))],flush=True)
 print('frame metric',[[format_entry(G,d,i,j)for j in range(len(d))] for i in range(len(d))],flush=True)
 if len(d)==2:
  assert B[0,0]*B[1,1]>=B[1,0]**2 and G[0,0]*G[1,1]>=G[1,0]**2
 return out
def main():
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument('k',type=int,choices=[9,10]);p.add_argument('F',type=int);p.add_argument('m',type=int)
 p.add_argument('--label',action='append',help='single comma-separated increasing label, repeat as needed')
 p.add_argument('--out',type=Path,help='exact rational JSON or JSON.gz')
 a=p.parse_args();cols=[tuple(map(int,c.split(',')))for c in a.label]if a.label else None
 out=data(a.k,a.F,a.m,cols)
 if a.out:
  op=gzip.open if a.out.suffix=='.gz'else open
  with op(a.out,'wt',encoding='ascii')as f:json.dump(out,f,separators=(',',':'))
  print('PASS: exact forms, ladder norm, Gram solve and Hermiticity',flush=True)
if __name__=='__main__':main()
