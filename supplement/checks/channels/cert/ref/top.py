from mixed import *
from high import expand
import os
def cols(t):
 spaces=[]
 for i in range(164,t+1):
  L=np.load(f'H{i}.npz')
  D=dict(zip(map(tuple,L['B'].tolist()),L['X']))
  for _ in range(t-i):D=expand(D,3)
  spaces.append(D)
 bs=sorted(set().union(*spaces))
 out=np.column_stack([np.array([g.get(b,np.zeros(len(next(iter(g.values()))),np.int64)) for b in bs]) for g in spaces])
 assert len(v.piv(out))==out.shape[1]
 return dict(zip(bs,out))
def impose(F,T):
 I=sorted(set(F)|set(T))
 Y=np.zeros((len(I),len(next(iter(T.values())))),np.int64)
 A=np.zeros((len(I),len(next(iter(F.values())))),np.int64)
 for i,b in enumerate(I):
  if b in F:A[i]=F[b]
  if b in T:Y[i]=T[b]
 j=v.piv(Y)
 W=Y@v.inverse(Y[j])%P
 V=(A-mm(W,A[j]%P))%P
 J=np.flatnonzero(V.any(1))
 return kn(V[J]) if len(J) else np.eye(A.shape[1],dtype=np.int64)
def main():
 L=np.load('raw44.npz');B=L['B'];X=L['X'].astype(np.int64)
 for p in [8,7]:
  D=dict(zip(map(tuple,B.tolist()),X))
  F={}
  for b,x in D.items():
   if p in b[4:]:
    c=list(b);c.pop(c.index(p,4));F[tuple(c)]=x.copy()
  if p==7:
   for b,x in D.items():
    if b[7]!=8:continue
    for i in range(4):
     if i<3 and b[i]+1==b[i+1]:continue
     a=list(b[:-1]);a[i]+=1
     F[tuple(a)]=F.get(tuple(a),0)+2*x
  F={b:x%P for b,x in F.items()}
  K=impose(F,cols(173-p));assert K.shape==({8:(127,41),7:(41,0)}[p]);print(p,K.shape,flush=True)
  X=mm(X,K)
  if not K.shape[1]:break
 assert X.shape[1]==0
if __name__=='__main__':main()

