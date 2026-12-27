from e2 import *
def dec(B,X,th):
 A=defaultdict(lambda:np.zeros(X.shape[1],np.int64))
 for b,x in zip(B,X):
  if sum(b[-3:])<th:continue
  for i,j,k in combinations(range(len(b)),3):
   a,c,d=b[i],b[j],b[k]
   if a+c+d<th:continue
   u=b[:i]+b[i+1:j]+b[j+1:k]+b[k+1:]
   A[u]+=x*((c-a)*(d-a)*(d-c)*(-1)**(i+j+k))
 return np.array(list(A.values()))%P
