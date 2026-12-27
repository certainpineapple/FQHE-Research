from cluster_char import *
from collections import Counter
def raw(h,e):
 a=Counter()
 for n,R in branches(h):
  p,q,l,r,s,t=n
  d0=h-2*minimum(h)-sum(v*c for v,k,c in R)
  assert not d0%2
  d0//=2
  if d0>e:continue
  row=[1]+[0]*(e-d0)
  for v,k,c in R:
   for i in range(1,v+1):
    for j in range(i,len(row)):
     row[j]+=row[j-i]
  a[(p+r+s+t,p+q+2*s+t)]+=row[-1]
 return a
def data(h):
 out=[]
 for line in open('modes%d.log'%h,encoding='utf-8-sig'):
  line=line.strip()
  a=Counter()
  for token in line.split():
   if ':' in token:
    k,c=token.split(':')
    a[tuple(map(int,k.split(',')))]=int(c)
  out.append(a)
 return out
def show(h):
 out=data(h)
 entries=[]
 for e,vals in enumerate(out):
  delta=vals-raw(h,e)
  assert vals==delta+raw(h,e)
  entries.append(delta)
  print(e,sum(vals.values()),sum(delta.values()),sum(delta.values())-(sum(entries[-2].values())if e else 0),dict(delta))
 for k in sorted(set().union(*entries)):
  print(k,[a[k]for a in entries])
if __name__=='__main__':show(3)

