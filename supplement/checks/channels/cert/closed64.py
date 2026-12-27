"""All-flux rank proof for the three ten-electron directions, with no numerical eigenvalue threshold."""
import tempfile
import fuse as f
from leading import *
from select64 import pure10,thresholds
from check39 import verify as verify39
import six13
import lift64
import step168

def raw10(rec):
 for t in (93,94):
  B,X,_,_,_,R=coord(t)
  assert rk(triple(B,X))==X.shape[1]
  if t==93:assert rk(e2(B,X))==45
  if t==94:
   K=null(np.vstack((e2(B,X),triple(B,X,52))))
   assert K.shape==(88,16)
   J=ordertest(B,X,K,[0,0,0,2,4,9,15],[0,-2,-2,-1,4])
   assert not J.shape[1]
   print('10/94, no decaying order-21 leading form in the 7+1 test',flush=True)
 for F in [19,20]:
  B,X=pure10(F)
  assert not triple(B,X).any()
  G,L=gets()[10,95]
  rec['pure'+str(F)]=mm(L,subrows(B,X,G))
 rec['W2']=tm(95,1)[1]
 assert rk(rec['W2'])==25
 # Six-body order 13: total degree 28. A first E1-zero leading form is a primary.
 B,X=solved(6,12,28)
 print('6/28',X.shape[1],rk(triple(B,X)),flush=True)
 assert X.shape[1]==rk(triple(B,X))==5

def elev(rec):
 for t,d in [(113,3),(114,9),(115,55),(116,134),(117,260),(118,407)]:
  B,X=h11(t)
  print('11',t,X.shape,flush=True)
  assert X.shape[1]==d
  if t in (115,116):
   K=null(e2(B,X.astype(np.int32)))
   assert K.shape[1]==(0 if t==115 else 17)
  if t==116:
   V=mm(X,K)
   assert rk(triple(B,V))==17
   Q=rightnull(triple(B,V,59))
   T=marked(B,V,Q,[(4,4)])
   A=unmarked(B,mm(V,T),[(6,14),(7,21)])
   assert (Q.shape[1],T.shape[1],A.shape[1])==(11,5,3)
   E=exactslot(11,t,25,B,X,mm(K,mm(T,A)))
   rec['eleven']=E[21,]

def twelve(rec):
 cppcheck()
 for t,F,d in [(140,27,127),(141,25,222),(142,25,364)]:
  B,X,K,_=assemble(t,F)
  print('12',t,F,X.shape,K.shape,flush=True)
  assert K.shape[1]==d
  if t==140:
   V=dchunk(X,K,np.int32)
   Q=rightnull(e2(B,V))
   assert Q.shape[1]==1
   print('12/140 E2',Q.shape,flush=True)
   E=exactslot(12,t,F,B,X,mm(K,Q))
   rec['twelve']=E[21,24][0]
   del V,Q
  del B,X,K
 lift64.test166()
 E,U=lift64.pre167()
 test167(E,U)
 del E,U
 step168.check168(rec)

def choice(rec):
 U,V,Z=[rec[k]for k in ['pure19','pure20','W2']]
 assert rk(U)==2 and rk(V)==5 and rk(Z)==25
 assert rk(np.hstack((U,V)))==5
 M=null(U.T).T
 G=null(np.column_stack((U,Z)).T).T
 assert M.shape==(26,28)and G.shape==(1,28)
 R=np.vstack([M[4:6],G])
 assert rk(mm(R,V))==3 and not mm(R,U).any() and not mm(G,Z).any()
 r64=load_rows(here/'rows64.json');r129=load_rows()
 assert set(r64)=={k for k in r129 if k[0]<10 or k==(10,95)}
 assert sum(len(v[1])for v in r64.values())==64
 for k,v in r64.items():
  H,Q,D=v
  assert H==r129[k][0]
  A=modular(r129[k][1],r129[k][2])
  Z=mm(R,A) if k[0]==10 else A
  T=modular(Q,D)
  assert T.shape==Z.shape
  for a,b in zip(T,Z):
   j=np.flatnonzero(b)[0]
   assert a[j] and not np.any((a*b[j]-b*a[j])%P)
 return R
def det(a):return int(nmod_mat((a%P).tolist(),P).det())
def finish(rec):
 R=choice(rec);G=R[-1:]
 print('pure rank',rk(mm(R,rec['pure20'])),'zero on cap 19',flush=True)
 H=mm(G,rec['twelve'])
 assert H[0,0]
 print('12/140 E2 nonzero entry',H[0,0],flush=True)
 A,B=[mm(R,X)for X in rec['eleven']]
 assert not B[-1].any()
 B[-1]=A[-1];A[-1]=0
 z=det(B);p=det(A+B);m=det(B-A)
 u=(p-m)*pow(2,-1,P)%P;v=((p+m)*pow(2,-1,P)-z)%P
 discr=(int(u*u)-4*v*z)%P
 assert v and pow(discr,(P-1)//2,P)==P-1
 assert all(det(B+x*A)==(z+u*x+v*x*x)%P for x in [2,4,13,-7])
 print('11/116 det ascending',z,u,v,'discriminant',discr,'non-square',flush=True)
 W=np.vstack([mm(R,rec['slot168']),mm(G,rec['extra168'])])
 print('13/168 last orders, det',det(W),'rank',rk(W),flush=True)
 assert W.shape==(4,4) and det(W)
 print('PASS: 64 projected multiplets, of which three at ten-body m=95, for all F >= 23',flush=True)
 return dict(eleven_const=B.tolist(),eleven_linear=A.tolist(),twelve=H.tolist(),thirteen=W.tolist(),
             pure=mm(R,rec['pure20']).tolist(),zero=mm(R,rec['pure19']).tolist())
def main():
 if '--compact' in sys.argv:
  with np.load(here/'small64.npz')as data:d=finish({k:data[k]for k in data.files})
  assert d==json.loads((here/'minors64.json').read_text('ascii'))
  return
 with tempfile.TemporaryDirectory(prefix='systems64_',dir=here)as ts:
  f.cache=Path(ts);rec={}
  raw10(rec);elev(rec);twelve(rec)
  six13.run()
  verify39()
  d=finish(rec)
 np.savez_compressed(here/'small64.npz',**rec)
 (here/'minors64.json').write_text(json.dumps(d,indent=1)+'\n',encoding='ascii')
if __name__=='__main__':main()
