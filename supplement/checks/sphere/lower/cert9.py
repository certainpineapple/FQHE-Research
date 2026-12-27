import numpy as np,verify as v,sys
from flint import nmod_mat
from math import comb
if not __debug__:raise RuntimeError
assert v.P==65521
def mod(A):return nmod_mat((A%v.P).tolist(),v.P)
def pivots(A):
 R,r=mod(A).transpose().rref()
 return np.array(R.tolist(),dtype=np.int64)[:r].astype(bool).argmax(axis=1)
def deriv(t):
 ops=v.ops(9,t);di={x:i for i,x in enumerate(v.ops(9,t-1))}
 D=np.zeros((len(di),len(ops)),dtype=np.int64)
 for j,B in enumerate(ops):
  for i,(d,r) in enumerate(B):
   if d+r==0 or (d-1,r) in B:continue
   C=B[:i]+((d-1,r),)+B[i+1:];K=tuple(sorted(C))
   D[di[K],j]+=(d+r)*(-1)**(i-K.index((d-1,r)))
 return D
def check(t,r):
 A=np.array([[int(x) for x in row.split(',')] for row in open(f'columns{t}.csv')],object)
 J=A[:,0].astype(int);X=A[:,1:]
 ops=v.ops(9,t)
 assert X.shape==(len(J),r) and min(J)>=0 and max(J)<len(ops) and len(set(J))==len(J)
 assert not np.any(deriv(t)[:,J].astype(object)@X)
 ops=[ops[j] for j in J]
 L=[x for x in v.configurations(9,t,t) if all(sum(x[:i])>=v.low(i) for i in range(1,9)) and (x[2]==2 or x[-1]>t-57 or sum(x[:7])<40)]
 B=np.loadtxt(f'rows{t}.csv',dtype=int,delimiter=',').tolist()
 assert len(B)==r and all(len(x)==9 and min(x)>=0 and sum(x)==t and all(i<j for i,j in zip(x,x[1:])) for x in B)
 Y=v.exact(9,B+L,ops)@X
 assert not np.any(Y[r:])
 assert len(v.piv((Y[:r]%v.P).astype('int64')))==r
 print(t,'checked',len(L),'rank at least',r,flush=True)
if __name__=='__main__':
 check(75,6)
 check(76,12)
