from test import *
def build(t):
 L=np.load('F'+str(t)+'.npz')
 X=mm(np.load('v'+str(t-26)+'.npz')['X'],L['K'])
 B=[L['B']];Y=[L['X']]
 for p in range(26,t-136):
  C=np.load('v'+str(t-p)+'.npz')['B']
  I=C[:,-1]<p;B.append(np.column_stack([C[I],np.full(I.sum(),p)]));Y.append(X[I])
  if t-p==137:break
  r,c,a=np.load('d'+str(t-p)+'.npy')
  Z=np.zeros((r.max()+1,X.shape[1]),np.int64)
  for h in range(0,len(r),50000):
   s=slice(h,h+50000);np.add.at(Z,r[s],X[c[s]]*a[s,None])
  X=Z%P*(-pow(p+1,-1,P))%P
  X=np.pad(X,((0,len(np.load('v'+str(t-p-1)+'.npz')['B'])-len(X)),(0,0)))
 B=np.vstack(B);X=np.vstack(Y)
 I=np.any(X!=0,1);B=B[I];X=X[I]
 print(t,len(B),B[:,-1].max(),flush=True)
 np.savez(f'p{t}',B=B,X=X)
if __name__=='__main__':
 for t in range(164,167):build(t)
