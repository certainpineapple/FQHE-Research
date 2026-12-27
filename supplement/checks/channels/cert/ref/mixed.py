from itertools import combinations,combinations_with_replacement as cm,accumulate
from collections import defaultdict
from math import comb
import numpy as np
from test import *
def cutoff(X,Y):
 x=[0]+list(accumulate(X));y=[0]+list(accumulate(Y))
 q=[[0]*5,[0,-2,-2,-2,-2],[0,-2,-2,-2,-2],[2,-1,-1,-1,-1],[4,2,2,2,3],[8,7,8,8,8]]
 for i in range(1,len(x)):
  for j in range(len(y)):
   if x[i]+y[j]<q[i][j]+comb(i,2)+2*i*j:return False
 return True
def basis(k,cx,cy,t):
 ys=defaultdict(list)
 for y in cm(range(cy+1),4):ys[sum(y)].append(y)
 return [x+y for x in combinations(range(cx+1),k) for y in ys[t-sum(x)] if cutoff(x,y)]
def derivative(B,k):
 ret={}
 for j,m in enumerate(B):
  for i,x in enumerate(m):
   if x and (i==0 or i==k or (i<k and x>m[i-1]+1) or (i>k and x>m[i-1])):
    ret.setdefault(m[:i]+(x-1,)+m[i+1:],[]).append((j,x*(1 if i<k else 1+m[k:].count(x-1))))
 rows=sorted(ret.values(),key=lambda row:(row[-1][0],len(row)))
 offsets=np.array([0]+list(accumulate(map(len,rows))),np.int32)
 pts=np.array([w for row in rows for w in row],np.int32)
 v.lib.setup(len(B))
 d=len(B)-v.lib.ranker(len(offsets)-1,offsets,pts[:,0].copy(),pts[:,1].copy())
 print(len(B),'TI',d,flush=True)
 if len(B)*d>100000000:return
 X=np.zeros((len(B),d),np.int32)
 if d:v.lib.solve(d,X)
 v.lib.setup(0)
 for i in range(0,d,12):
  w=X[pts[:,0],i:i+12]*pts[:,1,None]
  assert not np.any(np.add.reduceat(w,offsets[:-1],axis=0)%P)
 return X
if __name__=='__main__':
 B=basis(4,15,8,41);print(len(B),flush=True);print('low',len(basis(4,15,6,41)))
 X=derivative(B,4)
 assert X.shape==(23438,127)
 if X is not None:np.savez('raw44',B=B,X=X)
