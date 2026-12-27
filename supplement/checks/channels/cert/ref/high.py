from test import *
from math import prod
def expand(D,s):
 W=defaultdict(int)
 for b,x in D.items():
  for i in range(7):
   if i<3 and b[i]+1==b[i+1]:continue
   a=1 if i<4 else s
   W[b[:i]+(b[i]+1,)+b[i+1:]]+=a*x
 return {b:x%P for b,x in W.items()}
def high(d):
 a=d+21
 W=defaultdict(lambda:np.zeros(42,np.int64))
 for r,(offset,n) in enumerate([(0,30),(30,9),(39,3)]):
  L=np.load(f'H{166-r}.npz')
  D=dict(zip(map(tuple,L['B'].tolist()),L['X']))
  parts=[D]
  for i in range(r):parts.append(expand(parts[-1],3))
  c=1
  for i in range(r+1):
   for k in range(i+1):
    for u in range(k+1):
     for v0 in range(k-u+1):
      z=(u,v0,k-u-v0)
      Q=c*prod(comb(h+4,4) for h in z)%P
      for b,x in parts[r-i].items():
       y=tuple(h+j for h,j in zip(b[4:],z))
       if y[0]<=y[1]<=y[2]:W[b[:4]+(a+i-k-15,)+y][offset:offset+n]+=Q*x
   c=(-c*13*(r-i)*pow(a+i+1,-1,P))%P
 R=[]
 for b,x in W.items():
  if b[4]==b[3] or b[-1]>9:R.append(x)
  elif b[3]>b[4]:R.append(x+W.get(b[:3]+(b[4],b[3])+b[5:],0))
 K=kn(R) if R else np.eye(42,dtype=np.int64)
 print('high',d,K.shape,flush=True)
 B=[b for b in W if b[3]<b[4] and b[-1]<=9]
 X=mm(np.array([W[b] for b in B])%P,K)
 np.savez(f'high{d}',B=B,X=X)
if __name__=='__main__':
 for d in [7,8,9]:high(d)

