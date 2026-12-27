"""Minimal number of single-multiplet tests equivalent to B9+B10 on all N at fixed F."""
from local import *
def original_small(m,F):
 p=m-72;B=list(specs(10,m,F))
 fr,X=exact_hw(B)
 G=basis(9,72);Y=coef(9,72,G)
 assert Y.shape[1]==9 and rk(Y)==9
 A9=list(specs(9,72,max(18,F)))
 idx={b:i for i,b in enumerate(B)};d={a:i for i,a in enumerate(G)}
 W=np.zeros((len(A9),9+len(fr)),object)
 for j,a in enumerate(A9):
  if a in d:W[j,:9]=Y[d[a]]
  b=tuple(sorted(a+(p,)))
  if b in idx:W[j,9:]=X[idx[b]]*(-1)**sum(x>p for x in a)
 R=W[np.any(W!=0,axis=1)];rank=qrank(R)
 return len(fr),R.shape[1]-rank

@lru_cache(None)
def w(k,F,t):
 if t<0 or F<0:return 0
 return weights(k,F,t)[t]
def primary(k,F,m):
 if 2*m>k*F:return 0
 return w(k,F,m)-w(k,F,m-1)

def c10(F,m):
 assert F>=19 and 91<=m<=95
 if m==91:return 5 if F==19 else 6
 return primary(10,min(F,m-73),m)+(8 if F==m-72 else 9 if F>=m-71 else 0)
def dhw(k,F,m):
 tab={(9,71):[0,1],(9,72):[1,5,8],
      (10,91):[2,3],(10,92):[2,8,9],(10,93):[7,21,29,30],
      (10,94):[4,36,54,62,63],(10,95):[5,66,114,132,140,141]}
 a=16 if k==9 else 19
 if F<a:return 0
 v=tab[k,m];return v[min(F-a,len(v)-1)]
def counts(F):
 n9=w(9,F,72)-sum(dhw(9,F,m)for m in [71,72])
 n10=w(10,F,95)-sum(dhw(10,F,m)for m in range(91,96))
 new=[c10(F,m)-dhw(10,F,m)for m in range(91,96)]if F>=19 else [0]*5
 return n9,n10,new
def table():
 print('F  | B9  B10 | further 91..95 | sum_extra  B9+extra')
 for F in list(range(12,25))+[30,36,37,44,59]:
  x,y,z=counts(F)
  print(F,' |',x,y,' |',*z,' |',sum(z),x+sum(z),flush=True)
 assert w(10,23,90)==16257 and w(10,23,95)==23601 and counts(23)[1]==23356

def verify():
 data=load_rows()
 for k,m0,m1,low in [(9,71,72,16),(10,91,95,19)]:
  for m in range(m0,m1+1):
   for F in range(low,m-S[k-1]):
    d=quant(k,m,F,data)[1]
    print('Dhw',k,m,F,d,flush=True)
    assert d==dhw(k,F,m)
   assert samples[k,m]['hw']==dhw(k,m-S[k-1],m)
 for m,F,d in [(89,18,0),(90,18,0),(90,19,0),(91,19,5),(91,20,6)]:
  h,c=original_small(m,F)
  print('B9 only',m,F,h,c,flush=True)
  assert c==d and h==primary(10,F,m)
 print('PASS: every exceptional cap and every lift obstruction')
if __name__=='__main__':
 table()
 if '--table' not in sys.argv: verify()
