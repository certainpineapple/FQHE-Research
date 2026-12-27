from test import *
import ctypes as ct
lib=ct.CDLL('./merge.dll')
T=np.ctypeslib.ndpointer(np.int32,flags='C_CONTIGUOUS')
lib.merge.argtypes=[ct.c_int,ct.c_int,T,T,T,T]
def start(t):
 L=np.load('p%d.npz'%t);I=L['B'][:,2]==2
 B=L['B'][I].astype(np.int32);X=L['X'][I].astype(np.int32);w=X.shape[1]
 A=np.zeros(400000,np.int32);Y=np.zeros((len(A),w),np.int32)
 n=lib.merge(len(B),w,B,X,A,Y)
 assert n>0
 return {tuple((k>>s)&31 for s in (0,5,10,15))+((k>>20)&63,k>>26):y for k,y in zip(A[:n].tolist(),Y[:n].astype(np.int64)) if y.any()}
def div(D,mode):
 W=defaultdict(int);out={}
 for b in sorted(D,key=lambda x:-x[-1]):W[b]=D[b]
 for r in range(max(b[-1] for b in D),-1,-1):
  for b in list(x for x in W if x[-1]==r):
   x=W.pop(b)%P
   if not x.any():continue
   out[b]=x
   if not r:continue
   if mode==1:W[b[:-2]+(b[-2]+1,r-1)]+=x
   else:
    for m in range(1,min(r,4)+1):
     for I in combinations(range(4),m):
      c=list(b);c[-1]-=m
      for i in I:c[i]+=1
      if all(c[i]<c[i+1] for i in range(3)):W[tuple(c)]+=x*(-1)**(m+1)
 return out
def der(D):
 W=defaultdict(int)
 for b,x in D.items():
  for i,a in enumerate(b):
   if a and (i==0 or i>=4 or b[i-1]!=a-1):W[b[:i]+(a-1,)+b[i+1:]]+=a*x
 return {b:x%P for b,x in W.items() if (x%P).any()}
def get(t):
 D=start(t);print('start',t,len(D),flush=True)
 for _ in range(21):D=div(D,1)
 for _ in range(5):D=div(D,0)
 print('y2',len(D),min(b[-2] for b in D),flush=True)
 D={b:x for b,x in D.items() if b[-2]>=20}
 D={b[:4]+(b[-1],b[-2]-20):x for b,x in D.items()}
 for _ in range(5):D=div(D,0)
 assert all(D.get(b[:4]+b[-2:][::-1],0).tolist()==x.tolist() for b,x in D.items())
 Z={};r=0
 while D:
  for b,x in D.items():Z[b+(r,)]=x
  r+=1;D={b:(x*(-pow(r,-1,P)))%P for b,x in der(D).items()}
 print('done',t,len(Z),r,max(x[3] for x in Z),flush=True)
 np.savez(f'H{t}',B=np.array(list(Z)),X=np.array(list(Z.values())))
if __name__=='__main__':
 for t in range(164,167):get(t)

