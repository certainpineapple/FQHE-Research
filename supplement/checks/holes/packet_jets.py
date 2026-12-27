"""Check independent directions at the first few Taylor orders."""
import packets as p
from collections import Counter
from functools import lru_cache
import sys
def prove(k,E,limit=None,verbose=False):
 a0=min(p.cost((i,j,k-i-j))for i in range(k+1)for j in range(k-i+1))
 t=a0+E
 cols=sorted(p.allwords(k,t),key=lambda u:p.order(u[0]))
 if limit:cols=[(x,w) for x,w in cols if p.order(x)<=p.order(limit)]
 piv={};indices=[];num=0
 for b in p.targets(k,t):
    if any(sum(b[:l])<s for l,s in enumerate([0,0,1,3,8,16,26,39,54,71,91]) if l<=k):continue
    row=[p.coefficient(b,u)for x,u in cols];num+=1
    for j in range(len(cols)):
        if not row[j]:continue
        if j in piv:
            row=[(x-row[j]*t)%p.P for x,t in zip(row,piv[j])]
        else:
            piv[j]=[x*pow(row[j],-1,p.P)%p.P for x in row]
            indices.append(b);break
    if len(piv)==len(cols):break
    if num==480:break
 print(k,E,t,len(cols),len(piv),num,'pivots by charge (pivot count only):',dict(Counter(x for i,(x,_) in enumerate(cols)if i in piv)),flush=True)
 if verbose:print('indices',indices,flush=True)
 return piv,cols,indices
if __name__=='__main__':
 for u in sys.argv[1:]:
  k,E=map(int,u.split(','))
  prove(k,E)

