"""Small subcluster tests after a single three-particle fusion; all rows are exact mod 65521."""
from fuse import *
def unmarked(B,X,tests):
 # Collect E_1 rows violating any of the requested bounds q(i,0).
 # Group equal output labels, which also fixes the power of the center.
 n=len(B[0]);r=n-3
 assert all(1<=i<=r for i,q in tests)and max(b[-1] for b in B)<=28
 b=np.array(B,np.int32); active=np.any(X,axis=1);b=b[active]
 X=X[active].astype(np.int64)
 rows=defaultdict(lambda:np.zeros(X.shape[1],np.int64))
 bits=1<<b;allmask=bits.sum(axis=1)
 for l in combinations(range(n),3):
  y=[i for i in range(n)if i not in l]
  valid=np.zeros(len(b),bool)
  for i,q in tests:
   # Already ordered according to the original alternant.
   valid|=np.sum(b[:,y[:i]],axis=1)<comb(i,2)+q
  I0=np.flatnonzero(valid)
  if not len(I0):continue
  i,j,k=l
  a,c,d=b[I0,i],b[I0,j],b[I0,k]
  w=(c-a)*(d-a)*(d-c)*(-1)**(i+j+k)
  code=allmask[I0]-bits[I0,i]-bits[I0,j]-bits[I0,k]
  for h,z,u in zip(code,X[I0],w):rows[int(h)]+=int(u)*z
 out=[]
 for key,w in rows.items():
  z=w%P
  if not z.any():continue
  label=[j for j in range(29) if key&(1<<j)]
  assert len(label)==r
  out.append((label,z))
 R=np.eye(X.shape[1],dtype=np.int64);sizes=[]
 for i,q in tests:
  a=[z for label,z in out if sum(label[:i])<comb(i,2)+q]
  if a:R=rightnull(np.array(a,np.int64),R)
  sizes.append(R.shape[1])
 print('q(i,0)',tests,'remaining',sizes,flush=True)
 return R
def marked(B,X,K,tests):
 r=K.shape[1];sizes=[]
 for i,q in tests:
  I0=[j for j,b in enumerate(B) if b[2]==2 and sum(b[3:i+3])<comb(i,2)+7*i+q]
  K=rightnull(X[I0],K)
  sizes.append(K.shape[1])
 print('q(i,1)',tests,'initial',r,'remaining',sizes,flush=True)
 return K

def test167(E,U):
 # Need only one high exponent, 27. Set first center 0, second center 1.
 I0=[i for i,b in enumerate(E) if b[-1]==27 and b[2]==2]
 B=[E[i][3:-1]for i in I0]
 V=U[I0].astype(np.int32)
 eq=defaultdict(lambda:np.zeros(U.shape[1],np.int64))
 for b,v in zip(B,V):
  for i,j,k in combinations(range(9),3):
   lab=b[:i]+b[i+1:j]+b[j+1:k]+b[k+1:]
   if sum(lab[:4])>=38:continue
   a,c,d=b[i],b[j],b[k]
   eq[lab]+=v*((c-a)*(d-a)*(d-c)*(-1)**(i+j+k))
 M=np.array(list(eq.values()),np.int64)%P
 print('13/167 q(4,1), retained rows, rank',M.shape,rk(M),flush=True)
 assert rk(M)==36

def exactslot(n,t,b,B,X,T):
 # Compute the raw a, b from L_95 E on the relevant spectator slots.
 # E_2 kills the ten-electron subcoefficients of degree <=93.
 H=pure_data(n,t,b,B,X,T)
 A={}
 for (m,sp),arr in H.items():
  if m!=95 or (n==13 and sp[-1]<26):continue
  a,w,h,v=arr
  assert not h.any() and not v.any()
  A[sp]=np.array([a,w])
 return A
