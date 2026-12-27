"""Finite bookkeeping checks. No numerical extrapolation."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'source'))
from common import delta, labels
from math import comb
from itertools import product
import sympy as s
def upper_columns():
 table={(4,0):(0,0,3),(4,1):(3,0,6),
        (5,0):(0,0,3),(5,1):(1,0,10),(5,2):(6,1,21),
        (6,0):(0,0,1),(6,1):(0,0,9),(6,2):(3,0,21),(6,3):(3,3,49),
        (7,0):(0,0,3),(9,1):(0,0,9)}
 for (k,e),target in table.items():
  total=[0,0]
  for x in range(k+1):
   for z in range(k+1-x):
    y=k-x-z
    u=e+delta(k)-sum(comb(t,2)for t in (x,y,z))+y+2*z-z+1
    if u<0:continue
    assert y>=1 and u<=1
    if u:assert x>=1 and z>=1 and y>=2
    total[u]+=1
  assert (*total,len(labels(k,e))-total[0]-4*total[1])==target
 print('Formal column counts and relation hypotheses OK.')
def descent():
 excess=(-2,0,1,2,3)
 for k,(a,b) in enumerate(zip(excess,excess[1:]),2):
  h=delta(k+1)-delta(k)+1+b-a
  assert (9-k)*h+2*delta(k)+2*a==4
  assert 3*h-k==6-k
 print('Descent differences at n=3 and slopes OK.')
def counts():
 n,a,r,t,q,c,h=s.symbols('n a r t q c h')
 D=4*n-4; h=n+1-a
 count=s.Matrix([a-r,r,t,q,c,3*n-2*a-r-3*t-4*q-2*c])
 A,U,T,Q,B,S=count
 weights=s.Matrix([2*D+4,3*D+2,3*D,4*D-6,2*D,D])
 M=s.Matrix([[6,9,9,12,4,2],
             [9,14,13,17,7,3],
             [9,13,14,17,8,4],
             [12,17,17,22,11,5],
             [4,7,8,11,4,2],
             [2,3,4,5,2,2]])
 diff=(weights-M*count+M.diagonal().T).applyfunc(s.expand)
 expected=[2*h-r-3*t-4*q,3*h+1-2*r-4*t-5*q-c,
           -A-U-2*(T-1)-Q,n-2*a-2*t-2*q-c,
           2*n-4-r-2*t-3*q,2*c-2*h+r+2*t+3*q]
 for i,e in enumerate(expected):
  assert s.expand(e-diff[i])==0,(i,diff[i],e)
 internal=dict(zip("AUTQBS",[-2,-1,0,3,0,0]))
 from itertools import combinations
 table=[("BBS",8,9),("BBB",12,15),("ABB",10,14),("UBB",17,20),
        ("AAB",10,12),("ABS",6,7),("UAB",17,19),("UBS",11,12),
        ("UBSS",18,20),("AABS",16,19),("ABSS",12,14),("ABBS",16,21)]
 add={}
 for groups,book,goal in table:
  i=["AUTQBS".index(x)for x in groups]
  total=sum(internal[x]for x in groups)+sum(M[i,j]for i,j in combinations(i,2))
  assert total==book,(groups,total,book)
  add[groups]=goal-book
  print(groups,book,goal,goal-book)
 def eq(x,y):
  z=s.expand(x-y)
  assert z==0,z
 eq((2*diff[4]-(4*A+3*r+3*(c-2)+S)).subs(q,0),n-2-2*a-c-t)
 dA,Z,_,_,dB,e=diff.subs({q:0,t:0})
 S=S.subs({q:0,t:0})
 eq(dA+dB-2*(A-1)-4*(c-1)-S-2*r,2-n-e)
 X=dA-c;Y=dB-2*(c-1)-A
 eq(X,c-e);eq(Y,a+r-4-e)
 for g,aim in [('UAB',1),('UBS',1),('UBB',1),('UBSS',2),
               ('AABS',1),('ABSS',1),('ABBS',1)]:
  a1,b1=g.count('A'),g.count('B')
  assert add[g]-a1*b1-b1*(b1-1)==aim
 eq(Z+Y-A-S-(c-1),1-A-e)
 eq((Z-(c-1)).subs({a:r,c:n+s.Rational(3,2)*(1-r)}),n+2-2*r)
 eq((Z-c)+(Y-r)-S,-r-e)
 eq(Y-2*r,A-4-e)
 eq(X+(Y-2*r)+e-(A-1)-(S-1)-(c-1),1-n)
 eq(X+(Y-2*r)-S,-1-(3*r+e)/2)
 for v,j in [(n+1,0),(n,2)]:
  d=diff.subs({a:v,r:j,t:0,q:0,c:0}).applyfunc(s.expand)
  assert all(d[i]==0 for i in ([0,5] if not j else [0,1,5]))
 print('Contact table, twelve joint orders, merged centers and both boundary cases OK.')
def lower():
 p,T=s.symbols('p T')
 for k in range(2,7):
  R=(3*p+1)*k*k
  A=(7*p-1)*k*k-(3*p-1)*k+T+(k-2)*(T+R)
  E=p*(comb(3*k,2)-comb(k,2))+(p+1)*k*k+k*(2*(k-1)*(p-1)-1)+T+(k-2)*(T+R)
  assert s.expand(A-E)==0
  r=s.expand(7*(3*k+A-p*comb(3*k,2)-delta(3*k))+38)
  assert r==7*(k-1)*T+[49,315,910,1960,3591][k-2]*p+[94,129,227,430,780][k-2]
  for expr in ((3*p+1)*r-p-3-A,A-T-R):
   check=s.Poly(s.expand(expr.subs(p,p+3)),p,T)
   assert all(t>=0 for t in check.coeffs())and check.coeff_monomial((0,0))>0
  if k==6:assert s.expand(r.subs(T,15*p-2))==4116*p+710
  if k==5:assert r.subs(p,4)==8270+28*T
  if k==6:assert r.subs({p:4,T:58})==17174
  print('index k =',k,'n from slice bound:',r)
def channels():
 # Two independent counts, by occupancy and by a rectangle recursion.
 from functools import cache
 @cache
 def rect(a,b,t):
  if min(a,b,t)<0:return 0
  if t==0:return 1
  if not a or not b or t>a*b:return 0
  return rect(a,b-1,t)+rect(a-1,b,t-b)
 for n,expected in [(3,(4918,4869,363)),(4,(5420,5371,461)),(5,(5427,5378,464))]:
  L=13*n-7-5
  A=[[0]*45 for _ in range(7)]
  A[0][0]=1
  for j in range(L+1):
   for k in range(1,7):
    for l in range(j,45):A[k][l]+=A[k-1][l-j]
  assert all(A[6][t]==rect(6,L,t)for t in range(45))
  cur=(A[6][44],A[6][44]-49,A[6][44]-A[6][43]-28)
  assert cur==expected
  print('3/13, N=',3*n,'dimension, excluded, m=59 excluded:',cur)
def full():
 assert __debug__
 upper_columns();descent();counts();lower();channels()
if __name__=='__main__':full()
