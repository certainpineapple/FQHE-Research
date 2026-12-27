"""Triple measurement in the right ordered basis."""
from common import labels,index,base,sign,comb,prod,product,fall
from flint import fmpz_poly as Z
p=Z([0,1]); zero=Z(0); one=Z(1)
# W/( -3p(3p-1)/10 ) on the original order triple at 0
w0=[4*(6*p-1),18*p*(p-1),6*p*(p-1)*(3*p-4),3*(p-1)*(9*p-2),6*p*(p-1)*(3*p-4),2*p*(p-1)*(3*p-4)**2]
# Both sides have degree <=6 in p. Check seven distinct points with exact rationals.
if not __debug__:
 raise SystemExit("Run without -O")
for v in range(1,8):
 assert all(int(-3*v*(3*v-1)*a(v))==10*x for a,x in zip(w0,base(v)))
def convert(g):
 v=zero
 for rr in product(*(range(r+1) for d,r in g)):
  a=prod(comb(r,s)*fall(d+r,r-s)for (d,r),s in zip(g,rr))
  if a==0:continue
  h=tuple((d,s) for (d,r),s in zip(g,rr))
  if len(set(h))==3:v+=a*sign(h)*w0[index(3,1)[tuple(sorted(h))]]
 return v
w=tuple(map(convert,labels(3,1)))
