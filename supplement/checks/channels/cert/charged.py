"""Extra-flux theorem: four small certificates for n=5, h=1 and a direct graph check at n=4.
Requires only the local rows, cap dimensions and shared low-body determinant routine.
"""
from local import *
def seven():
 # P has D7 through 39, so for a physical f_t on seven electrons D^(t-39)f_t lies in D7,39.
 # At w=0 no Slater monomial can use the first two orbitals together.
 B=basis(7,39)
 Y=coef(7,39,B)
 all39=sorted(set(B)|set(specs(7,39,12)))
 T=subrows(B,Y,all39)
 for v in range(39,46):
  C=[b for b in specs(7,v,12) if b[:2]!=(0,1)]
  X=np.eye(len(C),dtype='int64');D=C
  for j in range(v,39,-1):
   E=list(specs(7,j-1,12));U={b:i for i,b in enumerate(E)}
   W=np.zeros((len(E),len(C)),np.int64)
   for a,b in enumerate(D):
    for i,x in enumerate(b):
     if x and (not i or x>b[i-1]+1):W[U[b[:i]+(x-1,)+b[i+1:]]]+=x*X[a]
   D,X=E,W%P
  M=np.hstack([subrows(D,X,all39),T])
  print('seven',v,'rows,cols,rank',*M.shape,rk(M),flush=True)
  assert rk(M)==M.shape[1]==[62,68,74,78,81,81,81][v-39]
def eight():
 for t in range(54,57):
  B,X=solved(8,14,t)
  Z=X[[b[:3]==(0,1,2)for b in B]]
  print('eight',t,'primary, triple rank',X.shape[1],rk(Z),flush=True)
  assert X.shape[1]==rk(Z)==[1,1,2][t-54]
def ten():
 # H^0 rows down to m=91..95. Since the cap 19 intersection is known, lift any modular
 # basis of the same dimension; use U_19 to generate the full weight spaces.
 n,F=10,19
 a=defaultdict(list)
 for t in range(91,96):
  B,X=solved(n,F,t)
  assert X.shape[1]==[2,2,7,4,5][t-91]
  for u in range(t,n*F-t+1):
   if u>t:
    C=basis(n,u,F)
    X=shift(B,C,X,F)
    B=C
   I0=[i for i,b in enumerate(B)if b[:2]==(0,1)]
   a[u].append(X[I0])
 for u in sorted(a):
  z=np.column_stack(a[u])
  print('ten',u,'at pair,columns,rank',*z.shape,rk(z),flush=True)
  assert z.shape[1]==rk(z)==[2,4,11,15,20,15,11,4,2][u-91]
def eleven():
 order=S[:]
 order[4:7]=[9,17,28]
 tests={h:v for h,v in gets().items()if h in [(8,55),(8,56),(9,74)]}
 for t in range(112,116):
  B=basis(11,t,21,order)
  f,X=hmod(B,equations(B),P)
  Y=test(B,X.astype(np.int64),tests)
  print('eleven',t,'labels,primary,remaining',len(B),len(f),Y.shape[1],flush=True)
  assert not Y.shape[1]
def graph():
 # A block has its two exponent-12 edges and two exponent-1 edges.
 from itertools import product
 vals=defaultdict(int)
 for a,b,c,d in product([0,1],repeat=4):
  vals[a+b+c+d]+=(a-b)**12*(c-d)**12*(a-c)*(b-d)
 assert [vals[i]for i in range(5)]==[0,0,-2,0,0]
 val=vals[2]**3*factorial(6)**2
 assert val==-4147200
 print('balanced binary evaluation at N=12',val,flush=True)
if __name__=='__main__':
 seven();eight();ten();eleven();graph()
 print('PASS: the four critical extra-flux reductions and the counterexample')
