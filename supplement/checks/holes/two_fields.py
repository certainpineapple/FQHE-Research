"""Two independent two-hole insertions. Exact rational check of all electron poles.
Basis entries are keyed by (charge,(color0_modes,color1_modes,color2_modes)).
"""
from fock import column,kernel,quality,add
from fractions import Fraction
import json
def makefields():
 U=kernel(2,3,0,True)[1][14]
 V=kernel(2,4,0,True)[1][16]
 return U,V
def verify(U,V):
 for key,F,q,d,P in [
  ('U',U,(1,1,0),1,{((),(),(1,)):1}),
  ('V',V,(1,0,1),3,{
    ((1,),(1,),(1,)):1,((),(1,1),(1,)):-1,((1,),(),(1,1)):-1,
    ((),(1,),(1,1)):1,((),(),(1,2)):1,((),(1,),(2,)):-1,
  })]:
  acc={}
  for (a,w),z in F.items():
   assert quality(a)<=quality(q)
   assert sum(a)==2
   from fock import weight
   assert weight(a)+sum(map(sum,w))==weight(q)+d
   add(acc,column(a,w),Fraction(z),0)
  assert {w:z for (a,w),z in F.items()if a==q}==P
  assert not acc
  def pole(alpha):
   return sum(z*prod_sign(alpha,w)for w,z in P.items())
  assert pole((0,0,1))==(-1 if key=='U' else 1)
  assert pole((1,0,1))==(-1 if key=='U' else 2)
  print(key,'terms',len(F),'all poles cancel. Highest component',P)
def prod_sign(alpha,w):
 v=1
 for k,x in zip(alpha,w):v*=(-k)**len(x)
 return v
def store_fields(U,V):
 d={k:[[q,w,str(x)]for (q,w),x in sorted(T.items())] for k,T in [('U',U),('V',V)]}
 with open('two_fields.json','w',encoding='utf8')as f:json.dump(d,f,ensure_ascii=False,indent=1)
def read_fields():
 with open('two_fields.json',encoding='utf8')as f:data=json.load(f)
 return tuple({(tuple(q),tuple(tuple(a)for a in w)):Fraction(x)for q,w,x in data[k]} for k in ['U','V'])
if __name__=='__main__':
 import sys
 if 'build' in sys.argv:store_fields(*makefields())
 verify(*read_fields())

