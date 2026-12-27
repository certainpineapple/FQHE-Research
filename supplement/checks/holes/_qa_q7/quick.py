"""Standard library only. Checks the printed certificate and recurrences, not its derivation."""
import csv
from pathlib import Path
from math import isqrt
here=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError("Enable assertions")
P=65521
assert all(P%i for i in range(2,isqrt(P)+1))
def table(f):
 with (here/f).open(newline='',encoding='ascii') as t:return [list(map(int,row)) for row in csv.reader(t)]
def determinant(A):
 # Bareiss elimination over the integers, no modular inverse or floating arithmetic.
 n=len(A);den=sign=1
 for j in range(n-1):
  pivot=next((i for i in range(j,n) if A[i][j]),None)
  if pivot is None:return 0
  if j!=pivot:
   A[j],A[pivot]=A[pivot],A[j]
   sign*=-1
  for i in range(j+1,n):
   for k in range(j+1,n):
    u,v=divmod(A[j][j]*A[i][k]-A[i][j]*A[j][k],den)
    assert not v
    A[i][k]=u
  den=A[j][j]
 return sign*A[-1][-1]
rows=table('certificate6.csv')
assert len(set(map(tuple,rows)))==len(rows)==92
assert all(len(x)==6 and x[0]>=0 and all(i<j for i,j in zip(x,x[1:])) for x in rows)
A=table('matrix92.csv')
assert len(A)==92 and all(len(x)==92 and min(x)>=0 and max(x)<P for x in A)
assert determinant(A)%P==57546
print('Bareiss: det of the supplied 92 x 92 matrix mod 65521 = 57546')
# Gaps in (D2) at the lower endpoint n=4 and slopes in n.
a={4:2,5:7,6:13,7:20,8:29,9:39,10:50}
def gap(k,n):return (3*n-k)*(a[k+1]+1-a[k])-k*(4*n-4)+2*a[k]
assert [gap(k,4) for k in range(4,10)]==[4,3,2,6,6,6]
assert [gap(k,5)-gap(k,4) for k in range(4,10)]==[2,1,0,2,1,0]
# Each recurrence is monotone: to prove d>=v one only tests d=v-1.
B={2:{2:-2,3:-1,4:-1},3:{2:0,3:2,4:1,5:2,6:3},
   4:{2:3,3:5,4:4,5:5,6:5,7:5,8:5},
   5:{2:9,3:9,4:9,**{i:9 for i in range(5,11)}},
   6:{2:15,3:15,**{i:15 for i in range(4,13)}},
   7:{2:22,**{i:22 for i in range(3,15)}}}
for k,first in [(3,4),(4,4),(5,5),(6,4),(7,3)]:
 for j in range(first,2*k+1):
  m=15 if (k,j)==(7,3) else min(B[k-1][l] for l in range(j-2,min(j,2*k-2)+1))
  d=B[k][j]-1
  assert (k-2)*d < k*m+j*max(1,B[k][j-1]-d)
# U_k(a)<=v for every m>=4 by a strict affine inequality in m.
for k,d,v in [(9,39,50),(8,29,39),(7,20,29),(6,13,20),(5,7,13),(4,2,7),
              (6,14,21),(5,8,14),(4,3,8),(3,-1,3),(1,-2,-1),(2,-1,1)]:
 def g(m):return (3*m-k)*(v+1-d)-k*(4*m-4)+2*d
 assert g(5)>=g(4)>0,(k,d,v)
print('Descent, decaying bounds for all allowed j, and affine inequalities passed.')
