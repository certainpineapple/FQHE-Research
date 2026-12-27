from exact_eval import *
from jets import mat
def verify():
 assert __debug__
 probe(7,0,('pp',),3)
 probe(9,1,('ppp','cc'),9)
 # At fixed points the entries of jets.mat after dropping the A and C
 # constants have polynomial degree <= 2*#B derivatives + 2*#singles
 # plus degree of A weights. More generously <= 2*k. The null vector
 # in the CA pair test introduces one further power.
 for P in range(3,19):
  assert mat(6,0,P,W=(1,2),B=True)==[24*P*(4*P+1)]
  assert mat(7,0,P,W=(1,2,3),Z=(4,))==[0,-8,-12*(P+1)]
  assert mat(7,0,P,U=(1,2),Z=(3,))==[0,0,1]
  a=4*P*(4*P+1);b=2*P*(3*P+1);c=4*b
  for u,w in [(1,2),(2,1)]:
   z=mat(7,0,P,U=(u,),W=(w,),B=True)
   assert z[0]==0 and z[2]-3*(P+1)*z[1]/2==-a*u*u-c*u*w
  for w,t,x in [(1,2,3),(1,2,4)]:
   z=mat(7,0,P,W=(w,t),B=True,Z=(x,))
   assert z[0]==2*x*x*(a*x*(w+t)+b*w*t)
 print('Critical identities passed: 16 exact interpolation values, degree <= 15.')
if __name__=='__main__':verify()
