"""Construct exact admissible ten-body directions and the rows of the closed-shell model."""
from local import *
def integer_inputs(t,F,count,data,seed):
 B=basis(10,t,F); fr,X=exact_hw(B)
 R=exact_eq(10,t,F,B,X,data)
 Y=kerint(R)
 assert Y.shape[1]==len(fr)-qrank(R) and not np.any(R@Y)
 assert rk(Y)==Y.shape[1]
 M=np.random.default_rng(seed).integers(-12,13,(Y.shape[1],count))
 A=Y@M.astype(object)
 Z=np.array([primitiverow(col)for col in (X@A).T],object).T.copy()
 print('source',t,F,len(fr),Y.shape, 'bits',max(abs(int(x)).bit_length()for x in Z.ravel()),flush=True)
 return B,Z

def op_lookup(B,X,G,t,kind):
 # Exact matrix entries at G, from a highest-weight input of degree t.
 m={b:i for i,b in enumerate(B)}
 Z=np.zeros((len(G),X.shape[1]),object)
 for j,b in enumerate(G):
  row=defaultdict(int)
  if kind=='id':row[b]=1
  if kind=='w':
   for e,v,s in contrib(b,1):row[e]+=s*(10*v-2*t)
  if kind in ('p','z'):
   for e,v,s in contrib(b,2):row[e]+=s*(10 if kind=='p' else 100*v)
   for a,_,s in contrib(b,1):
    for e,v,q in contrib(a,1):row[e]+=s*q*(-1 if kind=='p' else 3*t-30*v)
  for e,v in row.items():
   if v and e in m:Z[j]+=v*X[m[e]]
 return Z

def constrained_block(Q,den,Z,d):
 # Return d rows in the normalized left kernel of diag(1/den) Q Z.
 S=Q@Z
 N=kerint(S.T).T
 assert not np.any(N@S)
 I=rrows(S);J=[j for j in range(len(Q)) if j not in I]
 assert len(I)==Z.shape[1] and d<=len(J)==len(N)
 left=[];num=[]
 for j in J[:d]:
  i=np.flatnonzero(N[:,j])
  assert len(i)==1 and sum(N[i[0],l]!=0 for l in J)==1
  q=N[i[0]]
  L=q*np.array(den,dtype=object)
  assert int(L[j])%P
  left.append(((L%P).astype('int64')*pow(int(L[j]),-1,P))%P)
  num.append(primitiverow(q@Q))
 left=np.array(left,dtype='int64')
 assert np.array_equal(left,null(mm(modular(Q,den),(Z%P).astype('int64')).T).T[:d])
 return num,left

def mixed_block(Q,den,R):
 a=lcm(*den)
 T=np.array([a//u for u in den],object)
 return [primitiverow(v)for v in (R.astype(object)*T)@Q]
