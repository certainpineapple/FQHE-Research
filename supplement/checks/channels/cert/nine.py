"""Independent lower bound for a specified local exclusion, without determinant reconstruction at 95.
Count 10-particle highest weights satisfying all proper conditions, killed by E_1.
"""
from local import *
def proof():
 data=load_rows()
 B=basis(10,95,20)
 free,X=exact_hw(B)
 R=exact_eq(10,95,20,B,X,data)
 T=X[[b[2]==2 for b in B]]
 A=np.vstack([R,T])
 r=qrank(A)
 M=exact_eq(10,95,20,B,X,data,True)
 print('basis, highest weights, rank proper, rank with E1, rank with full local 95 tests',len(B),len(free),qrank(R),r,rk(np.vstack([A,M])),flush=True)
 assert len(free)-r==9 and rk(np.vstack([A,M]))==len(free)
 N=exact_eq(10,95,20,B,X,load_rows(here/'rows64.json'),True)
 assert rk(np.vstack([A,N]))==97
 print('rank with three ten-body directions',97,'leaves',len(free)-97)
 print('PASS: exactly 9 independent E1-kernel directions at cap 20, detectable by nine independent 95 tests')
if __name__=='__main__':proof()
