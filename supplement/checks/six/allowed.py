"""Exact, directly usable monomial bases for the p=4 and p=3 six-particle tests.

This separate construction uses only Vandermonde multiplication and exponent shifts.
It checks the orbit matrix by independent evaluation and exact integer rank factorizations.
"""
from pathlib import Path
from math import comb,prod,factorial,gcd
from collections import Counter,defaultdict
from itertools import permutations,combinations
from functools import cache
from time import perf_counter
import sys,json,gzip
import numpy as np
import exact_eval as ex
from flint import fmpz_mat,nmod_mat
here=Path(__file__).resolve().parent
K=6
pivprime=65521
slots=tuple(permutations(range(K)))
parity=tuple((-1)**sum(a>b for a,b in combinations(r,2))for r in slots)
perm=np.array(slots,dtype=np.int64)
sgn=np.array(parity,dtype=np.int64)
def rows(total,cap,gap=0,k=6,minimum=0):
 if k==0:
  if total==0:yield ()
  return
 if total>k*cap-gap*comb(k,2):return
 lo=max(minimum,total-(k-1)*cap+gap*comb(k-1,2))
 hi=min(cap-(k-1)*gap,(total-gap*comb(k,2))//k)
 for v in range(lo,hi+1):
  for tail in rows(total-v,cap,gap,k-1,v+gap):
   yield (v,*tail)
@cache
def vand(r):
 if r==1:return {tuple(range(K)):1}
 # Coefficients before multiplying by one more determinant.
 prev=vand(r-1)
 full={}
 for a,v in prev.items():
  for pm,s in zip(slots,parity):
   full[tuple(a[j]for j in pm)]=v*(s if (r-1)%2 else 1)
 ans={}
 for a in rows(15*r,5*r,r%2):
  v=0
  for (i,j,k,l,m,n),s in zip(slots,parity):
   v+=s*full.get((a[0]-i,a[1]-j,a[2]-k,a[3]-l,a[4]-m,a[5]-n),0)
  if v:ans[a]=v
 return ans
def encoded(B):
 return sum(B[...,i]<<(5*(5-i)) for i in range(K))
def arrays(P):
 D=vand(P)
 keys=encoded(np.array(list(D),dtype=np.int64))
 assert np.all(keys[:-1]<keys[1:])
 values=list(D.values())
 assert max(map(abs,values))*720*(1<<28)<1<<63
 return np.append(keys,(1<<31)-1),np.array(values+[0],dtype=np.int64)
def getcoef(A,d,keys,values,P):
 b=A-np.array(d,dtype=np.int64)
 legal=np.all((b>=0)&(b<=5*P),axis=2)
 code=encoded(np.sort(b,axis=2))
 I=np.searchsorted(keys,code)
 co=np.where(legal & (keys[I]==code),values[I],0)
 if P%2:
  for i,j in combinations(range(K),2):
   co*=np.where(b[...,i]>b[...,j],-1,1)
 else:co*=sgn
 return co
def build(P):
 assert P in (3,4)
 T=15*P-1
 keys,values=arrays(P)
 print('Delta^p',P,len(keys)-1,'nonzero sorted terms; max coeff',int(max(abs(values))),flush=True)
 L=ex.labels(6,3)
 groups=defaultdict(list)
 for i,S in enumerate(L):
  groups[tuple(d for d,r in S)].append((i,tuple(r for d,r in S)))
 arr=np.array(list(rows(T,5*P+3,1-P%2)),dtype=np.int64)
 cols=[[]for S in L]
 # A component weight is at most (5p+5)^(2*6)<2^56 (checked below).
 # The two exact 28-bit parts ensure that signed int64 accumulators never overflow.
 assert (5*P+5)**12<1<<56
 for s in range(0,len(arr),96):
  U=arr[s:s+96]
  A=U[:,perm]
  one=[A[:,:,i]+1 for i in range(K)]
  two=[one[i]*(one[i]+1)for i in range(K)]
  mask=(1<<28)-1
  for d,gg in groups.items():
   co=getcoef(A,d,keys,values,P)
   for idx,r in gg:
    h=np.ones_like(co)
    for i,u in enumerate(r):
     if u:h*=one[i]if u==1 else two[i]
    a=np.sum((h&mask)*co,axis=1)
    b=np.sum((h>>28)*co,axis=1)
    cols[idx].extend(int(x)+(int(y)<<28) for x,y in zip(a,b))
 data={tuple(map(int,k)):list(v)for k,v in zip(arr,zip(*cols)) if any(v)}
 return L,data
def independent(data,n):
 if not data:return []
 a=nmod_mat([[x%pivprime for x in row]for row in data.values()],pivprime)
 def pivots(b):
  W,r=b.rref()
  return [next(i for i,x in enumerate(row)if x)for row in W.tolist()[:r]]
 I=pivots(a.transpose());J=pivots(a)
 W=list(data.values());H=fmpz_mat([W[i]for i in I])
 assert len(I)==len(J)
 # First J columns give an independent set. Verify the exact factorization
 # for every coefficient row, even in columns not retained.
 R=fmpz_mat([[W[i][j]for j in J]for i in I])
 assert R.det()
 val=R.inv()*H
 exact,den=val.numer_denom()
 assert all(t*den==z for rw,rv in zip(val.tolist(),exact.tolist())for t,z in zip(rw,rv))
 assert fmpz_mat([[v[j]for j in J]for v in W])*exact==fmpz_mat(W)*den
 return J
def translate(P,D):
 if not D:return {}
 n=len(next(iter(D.values())))
 out={}
 for a in rows(sum(next(iter(D)))-1,5*P+3,1-P%2):
  q=[0]*n
  for j,x in enumerate(a):
   b=list(a);b[j]+=1
   key=tuple(sorted(b))
   if key in D:
    for i,t in enumerate(D[key]):q[i]+=(x+1)*t
  if any(q):out[a]=q
 return out
def orbit(P,a):
 # Evaluate on z_j=2^j. Slater determinant or a permanent divided by multiplicities.
 z=[2**i for i in a]
 if P%2==0:return prod(y-x for x,y in combinations(z,2))
 num=sum(1<<sum(j*a[p]for j,p in enumerate(order))for order in slots)
 d=prod(factorial(t)for t in Counter(a).values())
 assert num%d==0
 return num//d
def evaluate(P,C):
 X=[2**j for j in range(K)]
 factor=prod(y-x for x,y in combinations(X,2))**(P-1)
 val=[v(P)*factor for v in ex.Value(X).values(3)]
 total=[0]*len(val)
 for a,v in C.items():
  q=orbit(P,a)
  for j,c in enumerate(v):total[j]+=q*c
 assert total==val,'direct coefficient and derivative evaluations disagree'
def create(P):
 t0=perf_counter()
 L,C=build(P)
 T=15*P-1
 print('p',P,'t',T,'nonzero sorted rows',len(C),'build seconds',round(perf_counter()-t0,2),flush=True)
 evaluate(P,C)
 J=independent(C,len(L))
 assert len(J)==49
 g=[gcd(*(row[j]for row in C.values()))for j in J]
 D={a:[row[j]//v for j,v in zip(J,g)]for a,row in C.items()}
 assert all(any(row) for row in D.values())
 payload={'p':P,'k':6,'t':T,'symmetry':'alternating'if P%2==0 else 'symmetric',
  'notation':'[a1,...,a6] sorted. Each entry is the coefficient of ONE labelled monomial, with no orbit factor. Rows not stored are zero.',
  'indices_0based':J,'right_ordered_labels':[L[j]for j in J],'divisors':g,
  'rows':[[a,row]for a,row in D.items()]}
 raw=(json.dumps(payload,separators=(',',':'))+'\n').encode()
 out=here/f'allowed_p{P}_t{T}.json.gz'
 packed=gzip.compress(raw,compresslevel=9,mtime=0)
 if out.exists():assert gzip.decompress(out.read_bytes())==raw
 else:out.write_bytes(packed)
 assert gzip.decompress(out.read_bytes())==raw
 for k in (21,9,1,0):
  D=translate(P,D)
  J2=independent(D,49)
  assert len(J2)==k
  print('derivative rank',k,'rows',len(D),flush=True)
 print('Exact coefficient basis verified:',out.name,'bytes',len(packed),'total seconds',round(perf_counter()-t0,2),flush=True)
if __name__=='__main__':
 assert __debug__
 for P in [int(x)for x in sys.argv[1:]]or [4,3]:create(P)
