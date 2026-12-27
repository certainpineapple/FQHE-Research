"""Recompute the contacts of H59 at N=9 and H56 at N=12 from the raw rows.
The closed-shell result is proved in chapters 4, 5 and 7. These tests check
two exact contact tables; they are not a finite-size extrapolation.
"""
from contact import *
import os
p=65521
def pivot(P,d):
 v={b:w%p for b,w in d.items()if w%p}
 for b,h in P:
  r=v.get(b,0)
  if r:
   for t,w in h.items():v[t]=(v.get(t,0)-r*w)%p
 b=next(t for t,w in v.items()if w)
 z=pow(v[b],-1,p)
 P.append((b,{t:w*z%p for t,w in v.items()if w}))
def verify(count,N,F,num):
 records=json.loads((HERE/f'rows{count}.json').read_text('utf-8'))
 assert sum(len(a['num'])for a in records)==count
 out=[]
 c=[comb(F,j)for j in range(F+1)]
 for rec in records:
  k,m=rec['k'],rec['m']
  if k>N or 2*m>k*F:continue
  basis=[]
  for i,row in enumerate(rec['num'],1):
   raw={tuple(g):w for g,w in zip(rec['G'],row)if w}
   d,scale=project(raw,k,m,F)
   assert d and all(b[-1]<=F and sum(b)==m for b in d)
   assert not transpose_step(d,F,'U')
   pivot(basis,d)
   H=norm2(d,k,F)
   assert H>0
   z=sum(v*d.get(b,0)*prod(c[j]for j in b)for b,v in raw.items()if b[-1]<=F)
   assert z*scale==factorial(k)*H
   J=k*F-2*m
   if J==0:assert not transpose_step(d,F,'D')
   out.append(dict(k=k,m=m,row=i,N=N,F=F,**{'2J':J},scale=str(scale),Z=str(H),
     contact_prefactor_squared=str(comb(N,k)*(J+1)/H),rows=[[*b,v]for b,v in sorted(d.items())]))
  print('N F k m rank',N,F,k,m,len(basis),flush=True)
 assert len(out)==num
 if N==9:
  assert [r['row'] for r in out if r['k']==9]==[1,2,3]
 if N==12:
  assert len([r for r in out if r['k']==10])==3
  assert len(next(r for r in out if r['k']==10 and r['row']==1)['rows'])==23600
 dest=HERE/f'shell_{N}.json.gz'
 a=(json.dumps(out,separators=(',',':'))+'\n').encode('ascii')
 if dest.exists():assert gzip.decompress(dest.read_bytes())==a
 else:
  tmp=dest.with_suffix('.tmp')
  tmp.write_bytes(gzip.compress(a,compresslevel=5,mtime=0))
  os.replace(tmp,dest)
 print('PASS',dest.name,num,'contacts,',sum(len(r['rows'])for r in out),'derivatives, exact Riesz norms and within-block ranks',flush=True)
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Enable assertions')
 verify(59,9,16,31)
 verify(56,12,23,56)
