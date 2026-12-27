from high import *
from itertools import combinations_with_replacement
def step(B,X,l,down):
 R={};idx=[];I=[];A=[]
 for i,b in enumerate(B):
  for j,z in enumerate(b):
   cap=l if j<5 else 9
   if down:
    if not z or (0<j<5 and b[j-1]==z-1) or (j>5 and b[j-1]==z):continue
    c=z*(1 if j<5 else 1+b[5:].count(z-1))
   else:
    if z==cap or (j<4 and b[j+1]==z+1) or (5<=j<7 and b[j+1]==z):continue
    c=(cap-z)*(1 if j<5 else 1+b[5:].count(z+1))
   y=b[:j]+(z+(1 if not down else -1),)+b[j+1:]
   idx.append(R.setdefault(y,len(R)));A.append(c);I.append(i)
 Z=np.zeros((len(R),X.shape[1]),np.int64)
 for h in range(0,len(I),25000):
  s=slice(h,h+25000);np.add.at(Z,idx[s],X[I[s]]*np.array(A[s])[:,None])
 return list(R),Z%P
def solve(d):
 L=np.load(f'high{d}.npz')
 B=list(map(tuple,L['B'].tolist()));X=L['X']
 l=d+5
 C,Z=step(B,X,l,True)
 I=[i for i,b in enumerate(C) if b[4]>l]
 print(d,'der',np.count_nonzero(Z[I]),flush=True)
 assert not Z[I].any()
 I=[i for i,b in enumerate(C) if b[4]==l]
 B=[C[i] for i in I];X=Z[I]
 h=5*l+27-2*(d+39);print('slack',h,len(B),flush=True)
 assert h<=1
 c=1;U=[]
 while len(B):
  U.append((B,X*c%P));r=len(U)
  B,X=step(B,X,l,False);c=c*pow(r*(h-r-1),-1,P)%P
 D={}
 while U:
  B,X=U.pop()
  for i,b in enumerate(B):X[i]+=D.pop(b,0)
  if D:
   B+=list(D);X=np.vstack([X,np.array(list(D.values()))])
  if not U:break
  if len(U)==1:
   np.savez(f'low{d}',B=B,X=X%P)
  C,Y=step(B,X%P,l,True);D=dict(zip(C,Y))
 Q=dict(zip(B,X));Q.update({b:x for b,x in D.items() if b not in Q})
 K=kn(list(Q.values()));print(d,'lift',K.shape,flush=True);np.save(f'klow{d}',K)
if __name__=='__main__':
 for d in (7,8,9):solve(d)

