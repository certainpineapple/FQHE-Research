"""Physical checks of the full B operators and export of all multiplicity counts."""
from blocks import *
from grams import location
import numpy as np,csv
from original import dhw,c10,counts,primary,w
from local import ops
from time import perf_counter
def formal_highest(blk):
 # The derivative on determinants is the sum of the individual commutators.
 k,F,m=blk.k,blk.F,blk.m
 assert m==blk.t
 with np.load(location(k)[0])as f:Q=[tuple(map(tuple,b))for b in f['powers'].tolist()]
 ix={a:i for i,a in enumerate(ops(k,m-1))}
 M=np.zeros((len(ix),len(Q)),object)
 for j,q in enumerate(Q):
  for i,(d,r)in enumerate(q):
   if not d+r:continue
   a=q[:i]+((d-1,r),)+q[i+1:]
   if len(set(a))!=k:continue
   s=(-1)**sum(x>y for u,x in enumerate(a)for y in a[u+1:])
   M[ix[tuple(sorted(a))],j]+=s*(d+r)
 rows=np.array([b[-1]>F for b in blk.B])
 A=fmpz_mat(np.vstack((M,blk.Y[rows])).tolist())
 Z,d=A.nullspace()
 assert d>=1
 c=[int(Z[i,0])for i in range(len(Q))]
 q=gcd(*c); c=[x//q for x in c]
 assert A*fmpz_mat(len(c),1,c)==fmpz_mat(A.nrows(),1)
 use=[i for i,v in enumerate(c)if v]
 h={b:sum(c[j]*int(x[j])for j in use)for b,x in zip(blk.B,blk.Y)}
 h,g=primitive(h)
 assert all(b[-1]<=F for b in h)and not derivative(h)
 return h
def zero(k,F):
 t={9:72,10:95}[k];blk=ExactBlock(k,F,t);h=formal_highest(blk)
 g,B=blk.forms([h])
 assert g[0,0]>0 and B[0,0]==0
 print('PASS: allowed highest-weight direction',k,F,t,len(h),'terms, zero energy',flush=True)
def first(k,F):
 m=comb(k,2);blk=ExactBlock(k,F,m)
 h={tuple(range(k)):1}
 g,B=blk.forms([h]);x=B[0,0]/g[0,0]
 assert x>0
 print('first positive scalar',k,F,m,format(number(x),'.16E'),flush=True)
 return str(x)
def allrows():
 records=[]
 for F in range(8,60):
  R9,R10,d=counts(F)
  for k,t,u,m0 in [(9,72,R9,71),(10,95,R10,91)]:
   tot=0;extra=0
   for m in range(comb(k,2),min(t,k*F-t)+1):
    g=primary(k,F,m)
    ok=dhw(k,F,m)if m>=m0 else 0
    q=g-ok;tot+=q
    a=q if k==9 else d[m-91]if m>=91 and F>=19 else 0
    assert 0<=a<=q
    extra+=a
    records.append([F,k,t,m,k*F-2*m,g,ok,q,a])
   assert tot==u and extra==(R9 if k==9 else sum(d))
 with (here/'multiplicities.csv').open('w',encoding='utf-8',newline='')as f:
  w=csv.writer(f)
  w.writerow(['F','k','pole_t','m','2J','HW_dimension','allowed','exact_B_rank','new_for_B9_plus_B10_kernel'])
  w.writerows(records)
 print('PASS: multiplicities',len(records),'rows through the stable rank range',flush=True)
def orthogonal_example(k,F,m):
 obj=data(k,F,m)
 G=fmpq_mat([[fmpq_from_str(q)for q in r]for r in obj['projected_metric']])
 B=fmpq_mat([[fmpq_from_str(q)for q in r]for r in obj['form']])
 if G.ncols()!=2:return obj
 T=fmpq_mat([[1,-G[0,1]/G[0,0]],[0,1]])
 H=T.transpose()*G*T;A=T.transpose()*B*T
 assert H[0,1]==0 and H[1,1]>0
 D=[H[i,i] for i in (0,1)]
 N=[[format_entry(A,D,i,j) for j in (0,1)] for i in (0,1)]
 print('orthonormal compression',k,F,m,N,flush=True)
 obj['gram_schmidt_change']=[[str(q)for q in r]for r in T.tolist()]
 obj['orthogonal_norm2']=list(map(str,D))
 obj['orthogonal_form']=[[str(q)for q in r]for r in A.tolist()]
 obj['orthonormal_display']=N
 return obj
def fmpq_from_str(q):
 a=q.split('/');return fmpq(*map(int,a))
def main():
 start=perf_counter()
 allrows()
 tab=[]
 for k,F in [(9,16),(10,23)]:
  zero(k,F)
  tab.append({'k':k,'F':F,'lowest_m':comb(k,2),'scalar':first(k,F)})
 for k,F,m in [(9,16,72),(10,23,94),(10,23,95)]:
  tab.append(orthogonal_example(k,F,m))
 with gzip.open(here/'examples.json.gz','wt',encoding='ascii')as f:json.dump(tab,f,separators=(',',':'))
 print('PASS: full Gram forms and independent tests',round(perf_counter()-start,2),'seconds',flush=True)
if __name__=='__main__':main()
