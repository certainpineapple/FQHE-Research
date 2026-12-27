"""Reconstruct each local disk table from the determinant, with integer arithmetic."""
from cert15 import *
for k,t0,t1 in [(6,26,26),(7,39,39),(8,54,56),(9,71,74)]:
 for t in range(t0,t1+1):
  B,Y=data(k,t)
  rows=v.ops(k,t)
  A=np.loadtxt(v.here/'local'/f'disk_{k}_{t}.csv',delimiter=',',skiprows=1,dtype=np.int64)
  assert np.array_equal(B,A[:,:k])
  assert np.array_equal(v.exact(k,B,rows),A[:,k:])
  print('integer coefficients',k,t,len(B),len(rows),Y.shape[1],flush=True)
