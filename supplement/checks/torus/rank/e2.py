from blocks import *
from itertools import combinations
from collections import defaultdict
def e2(B,X):
 pos=defaultdict(lambda:np.zeros(X.shape[1],np.int64))
 for b,x in zip(B,X):
  if tuple(b[:3])!=(0,1,2):continue
  for i,j,k in combinations(range(3,len(b)),3):
   a,c,d=b[i],b[j],b[k]
   u=b[3:i]+b[i+1:j]+b[j+1:k]+b[k+1:]
   pos[u]+=x*((c-a)*(d-c)*(d-a)*(-1)**(i+j+k))
 M=np.array(list(pos.values()))%P
 return M
