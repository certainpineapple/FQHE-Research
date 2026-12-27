"""Obstruction for six electrons, three centers and d=13."""
from fuse import *
from itertools import permutations
def step(B,X,r=1):
 ix={};t=[];v=[];u=[]
 for n,b in enumerate(B):
  for j,x in enumerate(b):
   cap=15 if j<5 else 13
   if x==cap or (j not in (4,7)and x+1==b[j+1]):continue
   q=b[:j]+(x+1,)+b[j+1:]
   t.append(ix.setdefault(q,len(ix)));v.append((cap-x)*r%P);u.append(n)
 Z=np.zeros((len(ix),X.shape[1]),np.int64)
 for i in range(0,len(t),10000):
  s=slice(i,i+10000)
  np.add.at(Z,t[s],X[u[s]]*np.array(v[s],np.int64)[:,None])
 return list(ix),Z%P
def run():
 L=np.load(here/'ref'/'left8.npz');B,V=L['B'],L['X']
 J=null(V[B[:,4]>=16]);assert J.shape==(27,26)
 V=mm(V,J)
 sgn={p:(-1)**sum(i>j for i,j in combinations(p,2)) for p in permutations(range(3))}
 raw=defaultdict(int)
 for b,x in zip(B.tolist(),V):
  if b[4]>=16:continue
  for u,v0,w in set(permutations(b[5:])):
   for (a,c,d),s in sgn.items():
    if u+a<v0+c<w+d:raw[tuple(b[:5])+(u+a,v0+c,w+d)]+=x*s
 raw={b:x%P for b,x in raw.items() if (x%P).any()}
 G=list(raw);X=np.array(list(raw.values()),np.int64)
 print('raw',X.shape,flush=True)
 R=defaultdict(lambda:np.zeros(X.shape[1],np.int64))
 for r in range(13):
  if r:G,X=step(G,X,-pow(r,-1,P))
  for b,x in zip(G,X):
   v=15-r
   if v in b[:5]:continue
   d=tuple(sorted(b[:5]+(v,)))+b[5:]
   R[d]+=x*(-1)**sum(t<v for t in b[:5])
  print('level',r,X.shape,len(R),flush=True)
 M=np.array(list(R.values()),np.int64)%P
 Q=rightnull(M)
 print('rank',M.shape,Q.shape,flush=True)
 assert Q.shape==(26,0)
 print('PASS: no d=13 form')
if __name__=='__main__':run()
