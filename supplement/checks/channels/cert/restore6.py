"""Special six-electron remainder, n=5,F=30. Rebuild from the proof data of replay.py.
No use of a large-system spectral calculation.
"""
from restore import *
import lift64 as lift
import tempfile
def special(n,t,b,m):
 return [a for a in specs(n-9,t-m,b)if sum(max(21+i-x,0) for i,x in enumerate(a))<=m-72]
def block(B,X,t,F9,keep,small=False):
 n=len(B[0]);b=max(u[-1]for u in B);eq=[]
 charges=[]
 for m in [72,73,74]:
  slots=list(specs(n-9,t-m,b))
  valid=special(n,t,b,m)
  a=do9(B,X,t,m,valid if small else slots)
  z=evaluate(a,9*F9-144)
  if m==72:
   charges=z
   z=np.asarray([mm(keep,v)for v in z],np.int64)
  print('test9',n,t,m,len(z),rk(np.vstack(z)),flush=True)
  eq.append(np.vstack(z))
 K=null(np.vstack(eq))
 W=mm(np.vstack(charges),K)
 print('imposed',n,t,X.shape,K.shape,'defects',rk(W),flush=True)
 return K,charges
def hp(t,F9,keep):
 file=f.cache/f'proj_{t}.npz'
 if file.exists():
  with np.load(file)as D:return [tuple(b)for b in D['B'].tolist()],D['V']
 if t<=114:
  B,X=h11(t)
 else:
  B,V=mat72(11,t,t-91)
  K,E=block(B,V,t,F9,keep,True)
  X=dchunk(V,K,np.uint16)
  assert X.shape[1]=={115:63,116:142}[t]
 np.savez(file,B=np.array(B,np.int8),V=X)
 return B,X
def prop(t,F9,keep):
 fn=f.cache/f'prop{t}.npz'
 if fn.exists():
  D=np.load(fn);return D['H'].tolist(),[tuple(b)for b in D['B'].tolist()],D['V']
 B,X=hp(t,F9,keep)
 if t==113:H=[113]*X.shape[1]
 else:
  H,Q,V=prop(t-1,F9,keep)
  Y=shift(Q,B,V.astype('int64'),F9)
  Y=Y*np.array([11*pow(11*F9-h-t+1,-1,P)%P for h in H])[None,:]%P
  H=H+[t]*X.shape[1]; X=np.hstack((Y.astype(np.uint16),X))
 assert len(H)=={113:3,114:12,115:75,116:217}[t]
 print('prop',t,len(B),len(H),flush=True)
 np.savez(fn,H=H,B=np.array(B,dtype=np.int8),V=X)
 return H,B,X
def test12(F9,keep):
 f.hprop=lambda t:prop(t,F9,keep)
 t=140;b=27
 B,X,_=getlo(t,b)
 d={key:value for key,value in gets().items()if key[0]<9}
 I=np.array([all(sum(u[:i])>=max(s[i],t-(12-i)*b+s[12-i]) for i in range(4,12))for u in B])
 H=synd(B,X,12,t,b,d);H=mm(H,rightnull(mm(X[~I],H)))
 print('base',t,b,len(B),X.shape,H.shape,flush=True)
 V=dchunk(X,H,np.uint16)
 K,E=block(B,V,t,F9,keep,False)
 J=mm(H,K)
 W=mm(np.vstack(E),K)
 print('full12',J.shape,rk(W),flush=True)
 assert X.shape[1]==157 and H.shape[1]==155 and J.shape[1]==143
 assert rk(W)==16
 return B,X,J,W
def run():
 cppcheck()
 with tempfile.TemporaryDirectory(prefix='check_n5_',dir=here)as ts:
  old=f.hprop;f.cache=Path(ts)
  try:B,X,K,W=test12(30,np.empty((0,8),np.int64))
  finally:f.hprop=old
  I,C,Z,V=lift.direct_cap(B,X,K)
  assert Z.shape==(143,131)
  del X,B
  M=probe(140,1100)
  J=lift.obstruction(140,C,V,M)
  A=lift.lifted_D(M)
  D=null(np.column_stack([A,J]))
  r=[rk(J),rk(A),rk(np.column_stack([A,J]))]
  print('13/166 obstruction',len(M),'rows ranks',r,'left',D.shape,flush=True)
  assert r==[124,40,128]and D.shape==(201,73)
  assert A.shape[1]+J.shape[1]-128-43==30
  U=mm(mm(W,Z),D[A.shape[1]:])
  assert not U.any()
  print('PASS: all eight omitted m=72 directions recovered for the n=5 obstruction at F=30')
if __name__=='__main__':run()
