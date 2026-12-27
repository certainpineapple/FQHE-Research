"""A 92-row certificate using direct coefficient formulas without polynomial divisions."""
from test import *
from functools import lru_cache
import sys
@lru_cache(None)
def minor(a,c):
 # Small integer determinant, expanded in the first column.
 if not a:return 1
 if a[0]>c[0] or a[-1]+5<c[-1]:return 0
 s=0
 for j,h in enumerate(a):
  r=c[0]-h
  if r<0:break
  if r<=5:s+=(-1)**(j+r)*comb(5,r)*minor(a[:j]+a[j+1:],c[1:])
 return s
def compute(q='v141all.npz'):
 S=np.loadtxt('certificate6.csv',dtype=np.int64,delimiter=',')
 assert S.shape==(92,6) and np.all(S[:,0]>=0) and np.all(np.diff(S,axis=1)>0)
 A=np.load(q)
 B=A['B'];X=A['X'].astype(np.int64)
 assert X.shape[1]==65 and B.max()<=28 and np.all(B.sum(1)==141)
 M={tuple(b[3:]):x for b,x in zip(B.tolist(),X) if b[2]==2}
 L=np.load('six27.npz')
 B=L['B'];X=L['X'].astype(np.int64)
 assert X.shape[1]==27 and np.all(B.sum(1)==68)
 terms=[(tuple(b[:6]),x) for b,x in zip(B.tolist(),X) if b[6]==0 and b[8]==13]
 triples=defaultdict(list)
 for h in combinations(range(3,29),3):triples[sum(h)].append(h)
 J=[]
 for b in S.tolist():
  c=tuple(b)
  z=tuple(i+5 for i in c)
  left=np.zeros(65,np.int64);right=np.zeros(27,np.int64)
  for r in triples[138-sum(z)]:
   x=M.get(tuple(sorted(r+z)))
   if x is None:continue
   u,v0,w=r
   s=(-1)**sum(i>j for i in r for j in z)
   left+=s*(v0-u)*(w-u)*(w-v0)*x
  for a,x in terms:
   if all(0<=i-j<=5 for i,j in zip(c,a)):right+=minor(a,c)*x
  J.append(np.r_[left,right]%P)
 return np.array(J)
if __name__=='__main__':
 A=compute(*sys.argv[1:2])
 d=int(nmod_mat(A.tolist(),P).det())
 print('target rank, source rank, joint rank, determinant mod',P,
       len(v.piv(A[:,:65])),len(v.piv(A[:,65:])),len(v.piv(A)),d,flush=True)
 assert d and len(v.piv(A))==92
 if len(sys.argv)>2:assert np.array_equal(A,np.load(sys.argv[2]))
