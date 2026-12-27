from small import *
def extra(d):
 A=np.load(f'high{d}.npz');C=np.load(f'low{d}.npz');K=np.load(f'klow{d}.npy')
 B=np.vstack([A['B'],C['B']]);V=mm(np.vstack([A['X'],C['X']]),K)
 I=np.any(V,1);B=B[I];V=V[I]
 def tests(B):
  x=B[:,:5].cumsum(1);y=B[:,5:].cumsum(1)
  yield B[:,2]==2
 J=kn(V[B[:,2]==2])
 assert J.shape==(41,27)
 np.savez('left8',B=B,X=mm(V,J))
