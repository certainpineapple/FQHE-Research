"""Vanishing-order certificates for symmetric no-triple polynomials."""
from itertools import combinations_with_replacement as multi, product
from math import comb
from collections import defaultdict,Counter
from functools import lru_cache
P=65521
def r0(c,s):return 2*c*(c-1)+2*c*s+s*(s-1)
def labels(c,s,t,L,H,p,cap=None):
 # T degree t in both species, with individual caps L for y and H for x
 if t<0 or c*L+s*H<2*t or (c and L<0) or (s and H<0):return []
 constraints=[(i,j,p[2*i+j]-r0(i,j))for i in range(c+1)for j in range(s+1)
              if 2*i+j<len(p) and p[2*i+j]>r0(i,j)]
 def variants(n,maxd,bounds):
  def go(a,parts,sm):
   if len(parts)==n:
    for k,b in bounds.items():
     if sum(parts[-k:])>maxd*k-b:return
    yield sm,parts
    return
   k=len(parts)+1
   for x in range(max(a,bounds.get(k,0)-sm),min(maxd,(t-sm)//(n-k+1))+1):
    yield from go(x,parts+(x,),sm+x)
  yield from go(0,(),0)
 Q=defaultdict(list)
 for m,u in variants(s,H,{j:z for i,j,z in constraints if not i}):
  Q[m].append(u)
 both=[(i,j,z)for i,j,z in constraints if i and j]
 out=[]
 for m,y in variants(c,L,{i:z for i,j,z in constraints if not j}):
  for x in Q[t-m]:
   if all(sum(y[:i])+sum(x[:j])>=z and sum(y[-i:])+sum(x[-j:])<=i*L+j*H-z for i,j,z in both):
    out.append((y,x))
    if cap and len(out)>cap:return None
 return out
def piv(sets,extra=(),p=P):
 # columns in product of divided-powers monomial symmetric bases
 pivots={}
 def reduce(row):
  while row:
   j=max(row);z=row[j]
   if j not in pivots:
    v=pow(z,-1,p);pivots[j]={i:k*v%p for i,k in row.items()}
    return
   for i,k in pivots[j].items():
    a=(row.get(i,0)-k*z)%p
    if a:row[i]=a
    elif i in row:del row[i]
 for j,(a,b)in enumerate(sets):
  row={}
  for r,v in enumerate((a,b)):
   for x,m in Counter(v).items():
    if x==0:continue
    i=v.index(x);u=v[:i]+(x-1,)+v[i+1:]
    row[(u,b) if not r else (a,u)]=x*m
  for i,z in extra[j] if extra else ():
   if z%p:row[i]=z%p
  reduce(row)
 return len(sets)-len(pivots)
def test(n,t,L,p,cap=100000,details=False):
 data=[]
 for c in reversed(range(n//2+1)):
  s=n-2*c
  m=2*L-2*n+4
  q=L-n+2-s
  u=t-r0(c,s)
  labs=labels(c,s,u,m,q,p,cap=cap)
  if labs is None:
   data.append((c,s,'?',None));continue
  if labs or details:data.append((c,s,len(labs),piv(labs)))
 return data
def verify():
 p=[0,0,0,2,4,6,12,20,29,39,51,63]
 for n,t,L,expected in [(12,76,13,[(6,0,32,0),(5,2,59,0)]),(13,91,14,[(6,1,165,0),(5,3,32,0)])]:
  assert (n*p[n-1]+n-3)//(n-2)==t and L==t-p[n-1]
  r=test(n,t,L,p)
  print(n,t,L,r,flush=True)
  assert r==expected
  p.append(t+1)
 p.append((14*p[-1]+11)//12)
 print('p',p,flush=True)
 assert p[-1]==108
if __name__=='__main__':verify()
