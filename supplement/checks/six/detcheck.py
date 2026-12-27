"""Second determinant implementation by integer interpolation with a degree bound."""
from flint import fmpz_poly as Z
import flint as f
from time import perf_counter
def interpolate(A):
 n=len(A)
 assert all(len(r)==n for r in A)
 mx=min(sum(max(x.degree()for x in row)for row in B)for B in [A,list(zip(*A))])
 def val(p):
  return f.fmpz_mat([[v(p)for v in row]for row in A]).det()
 T=perf_counter()
 data=[val(3+i) for i in range(mx+1)]
 print('integer interpolation: order',n,'degree bound',mx,'sample time',round(perf_counter()-T,2),flush=True)
 # The nth forward difference divided by n! is the Newton coefficient.
 g=Z(0);basis=Z(1);fact=1
 for j in range(mx+1):
  q,r=divmod(data[0],fact)
  assert not r
  g+=basis*q
  basis*=Z([-3-j,1])
  data=[b-a for a,b in zip(data,data[1:])]
  fact*=j+1
 assert g(2)==val(2) and g(-1)==val(-1)
 print('actual degree',g.degree(),'leading coefficient bits',int(g.leading_coefficient()).bit_length(),'time',round(perf_counter()-T,2),flush=True)
 return g
