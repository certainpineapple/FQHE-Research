import sympy as s
from itertools import product
u,v=s.symbols('u v')
E=s.symbols('a b c d')
Z=[1,0,*E,0,0]
ev=[s.expand(s.polys.polyfuncs.symmetric_poly(i,*[u,u,u,v,-3*u-v]))for i in range(2,6)]
def mon(d):
 return [s.prod(x**r for x,r in zip(E,t))for t in product(*(range(d//m+1)for m in range(2,6)))if sum(r*m for m,r in enumerate(t,2))==d]
def ker(d):
 X=mon(d);M=s.zeros(d+1,len(X))
 for j,a in enumerate(X):
  p=s.Poly(a.subs(dict(zip(E,ev))),u,v)
  for i in range(d+1):M[i,j]=p.coeff_monomial((i,d-i))
 return [s.expand(sum(x*y for x,y in zip(a,X)))for a in M.nullspace()]
def L(f,j):
 g=0
 for m in range(2,6):
  y=-(m+1)*Z[m+1]+(6-m)*2*Z[2]*Z[m-1]/5 if j==1 else (m+2)*Z[m+2]-2*Z[2]*Z[m]-(6-m)*3*Z[3]*Z[m-1]/5
  g+=s.diff(f,Z[m])*y
 return s.expand(g)
if __name__=='__main__':
 assert __debug__
 R={}
 for d in range(9,13):
  X=mon(d);K=ker(d)
  Y=K if d<=10 else [L(f,j)for j in (1,2)for f in R.get(d-j,[])]+[f*Z[i]for i in range(2,6)for f in R.get(d-i,[])]
  M=s.Matrix([[s.Poly(y,*E).coeff_monomial(x) for y in Y]for x in X])
  J=M.rref()[1];R[d]=[Y[i]for i in J]
  assert len(K)==len(J)=={9:1,10:2,11:2,12:4}[d]
  assert all(s.expand(g.subs(dict(zip(E,ev))))==0 for g in Y)
  print(d,len(X),len(K),len(J),J, K if d<=10 else '')
