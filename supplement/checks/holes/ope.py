"""Verify the stated extra insertion X over the rationals."""
from collections import defaultdict
from math import prod
from itertools import product
import sympy as s
b=s.symbols("b0:3")
c=s.symbols("c0:3")
q_terms={
 (1,-1,1):s.Integer(1),
 (0,1,0):-b[2],
 (0,0,1):-(c[0]+c[1]+3*b[0]**2+3*b[1]**2)/2-2*b[0]*b[1]-2*(b[0]+b[1])*b[2],
}
t=s.Symbol("t")
acc=defaultdict(lambda:s.Integer(0))
for q,h in q_terms.items():
 for i in range(3):
  a=tuple(x+int(i==j) for j,x in enumerate(q))
  B=2*sum(b)+b[i]
  C=2*sum(c)+c[i]
  v=(-1)**(sum(q[:i])%2)*t**q[i]*h.subs({b[i]:b[i]-1/t,c[i]:c[i]-1/t**2})
  assert (v*t**2).expand().is_polynomial(t)
  z=s.diff(v*(1+B*t+(B**2+C)*t**2/2),t,i).expand()
  for term in s.Add.make_args(z):
   d=term.as_powers_dict().get(t,0)
   if d<0:acc[(a,d)]+=term/t**d
for idx,z in sorted(acc.items()):
 a=s.expand(z)
 print(idx,a)
 assert a==0
print('X: all principal parts cancel')

