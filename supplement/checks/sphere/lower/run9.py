from base9 import *
from collections import defaultdict
def bound(d):
 r=d-32
 A=sum(len(parts(j,4)) for j in range(5,r+1))-1
 B=0
 for i in range(d-36+1):
  for x in parts(i,3):
   for j in range(d-36-i+1):
    for y in parts(j,3):
     if (x or 3 in y) and i+j-len(y)>=3:B+=1
 C=sum(len(parts(i,2))*len(parts(j,5)) for i in range(d-44+1) for j in range(d-44-i+1))
 return A+B+C+int(d==56)
def apply(X,d,j,der):
 dst={x:i for i,x in enumerate(parts(d+j))}
 out=np.zeros((len(dst),X.shape[1]),np.int64)
 groups=defaultdict(list)
 for i,x in enumerate(parts(d)):
  def add(y,c):
   groups[c%P].append((dst[tuple(sorted(y,reverse=True))],i))
  if not der:add(x+(j,),1);continue
  for s in set(x):
   a=list(x);a.remove(s);a=tuple(a);c=x.count(s)
   if s+j<=9:add(a+(s+j,),c*(s+j)*(-1)**j)
   if j==2:add(x+(2,),-2*c)
   if s!=2:add(a+(s-1,j+1),c*(10-s)*pow(9,-1,P)*(2 if j==1 else -3))
 for c,ids in groups.items():
  a,b=np.array(ids).T
  if len(set(a))==len(a):out[a]+=X[b]*c
  else:np.add.at(out,a,X[b]*c)
 return out%P
def step(d):
 B=bound(d);print('degree',d,'target',B,flush=True)
 if d<=40:return np.load(f'base{d}.npy')
 blocks=[]
 for j in range(1,min(9,d-39)+1):
  if j<=2:blocks.append(apply(D[d-j],d-j,j,True))
  if j>=2:blocks.append(apply(D[d-j],d-j,j,False))
 A=np.hstack(blocks)
 rng=np.random.default_rng(d)
 order=rng.permutation(len(A))
 for m in [2*B+50,5*B+100,len(A)]:
  J=pivots(A[order[:m]].T)
  if len(J)>=B:break
 print(A.shape,len(J),flush=True)
 assert len(J)==B
 return A[:,J]
if __name__=='__main__':
 D={}
 for d in range(39,57):
  D[d]=step(d)
  assert D[d].shape[1]==bound(d)

