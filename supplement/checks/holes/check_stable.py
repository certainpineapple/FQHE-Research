"""Cross-check the stable series and independent lower bounds, up through generation and relation degrees."""
from pathlib import Path
from math import comb
from collections import Counter
from compare import raw
def series(h,e):
 def den(num,ds):
  v=(num+[0]*(e+1))[:e+1]
  for i in ds:
   for j in range(i,e+1):v[j]+=v[j-i]
  return v[e]
 if h==1:return den([1,1,2],[1])
 if h==2:return den([2,2,5,3,2,1,1],[1,2])+den([0,0,0,1,1],[1])
 return den([1,5,6,10,11,10,6,6,3,3,1,1,0,1],[1,2,3])+den([0,0,0,1,2,3,0,1,0,1],[1,1])+den([0,0,0,0,1,2,2,1],[1])
def main():
 keys={}
 for fn in ('modes3.log','modes3_high.log'):
  for line in Path(fn).read_text(encoding='utf-8-sig').splitlines():
   a=dict(t.split('=')for t in line.split()if '=' in t)
   e=int(a['e'])
   v=sum(raw(3,e).values())+sum(k for u,k in [(4,1),(5,2),(6,2),(7,1)]if u<=e)
   assert int(a['n'])-int(a['rank'])==int(a['dim'])==series(3,e)==v
   keys[e]=v
 assert sorted(keys)==list(range(14))
 for fn in ('edge.log','edge1.log'):
  for s in Path(fn).read_text(encoding='utf-8-sig').splitlines():
   if not s or s.startswith('h'):continue
   h,e,n,r,d=map(int,s.split()[:5])
   if h<=3:
    assert d==n-r==series(h,e)
 for e in range(64):
  for h in (1,2,3):
   v=sum(raw(h,e).values())+(sum(k for u,k in [(4,1),(5,2),(6,2),(7,1)]if u<=e) if h==3 else 0)
   assert v==series(h,e)
 for h in [1,2,3]:
  print(h,[series(h,e)for e in range(16)])
 print('All certificate and formula checks passed.')
if __name__=='__main__':main()
