from cert9 import *
import json
for t in range(71,75):
 L=[x for x in v.configurations(9,t,t) if all(sum(x[:i])>=v.low(i) for i in range(1,9))]
 ops=v.ops(9,t);B=[x for x in L if x[2]==2]
 r=mod(v.exact(9,B,ops)).rank()
 if t==74:
  K=np.array(json.load(open('disk_9_74.json'))['right_kernel_as_rows'],object)
  assert mod(K).rank()==3 and K.shape==(3,79)
  J=np.flatnonzero(np.any(K!=0,axis=0))
  assert not np.any(v.exact(9,L,[ops[i] for i in J])@K[:,J].T)
 assert r==len(ops)-(3 if t==74 else 0)
 print(t,r,flush=True)
