"""Verify all primitive rows from the sample labels in samples.json.
No previous ranks, cached bases, or floating-point nullspaces are trusted.
"""
from core import *
samples={(v['k'],v['m']):v for v in json.loads((here/'samples.json').read_text('utf-8'))}
def subrows(B,X,G):
 I={b:i for i,b in enumerate(B)}
 Z=np.zeros((len(G),X.shape[1]),X.dtype)
 for j,b in enumerate(G):
  if b in I:Z[j]=X[I[b]]
 return Z

def modular(Q,scales):
 A=(Q%P).astype(np.int64)
 return A*np.array([pow(int(x),-1,P)for x in scales],np.int64)[:,None]%P

def row_record(n,t,v):
 G=[tuple(g)for g in v['G']]
 assert len(set(G))==len(G) and all(len(g)==n and sum(g)==t and min(g)>=0 and tuple(sorted(set(g)))==g for g in G)
 if t<S[n]:
  assert not ops(n,t) and v['rank']==0
  return G,np.eye(len(G),dtype=object),[1]*len(G)
 Y=coef(n,t,G)
 J=rrows(Y); r=len(J)
 assert r==v['rank']
 if len(G)==r:return G,np.zeros((0,r),dtype=object),[]
 # Exact left kernel. Check the identity rather than rely on a mod-p null vector.
 T=kerint(Y.T).T
 assert T.shape==(len(G)-r,len(G)) and not np.any(T@Y)
 E=[j for j in range(len(G))if j not in J]
 Q=[];scales=[]
 for j in E:
  h=np.flatnonzero(T[:,j])
  assert len(h)==1
  q=T[h[0]]
  if q[j]<0:q=-q
  assert sum(q[l]!=0 for l in E)==1
  Q.append(q);scales.append(int(q[j]))
 Q=np.asarray(Q,object)
 assert np.array_equal(modular(Q,scales),null(Y.T).T)
 return G,Q,scales

def save_rows(data,file):
 a=[dict(k=n,m=t,G=G,den=d,num=Q.tolist())for (n,t),(G,Q,d) in sorted(data.items())]
 s=json.dumps(a,ensure_ascii=False,separators=(',',':'))+'\n'
 if file.exists():assert s==file.read_text('utf-8'),str(file)
 else:file.write_text(s,encoding='utf-8')

def load_rows(file=here/'rows129.json'):
 a=json.loads(file.read_text('utf-8'))
 return {(v['k'],v['m']):([tuple(b)for b in v['G']],np.array(v['num'],object),v['den'])for v in a}

def checks_of(data):
 return {h:(G,modular(Q,d))for h,(G,Q,d)in data.items()}

def gets(): return checks_of(load_rows())

def geth(n,t,F,checks):
 B=basis(n,t,F)
 if not B:return [],np.empty((0,0),np.int64)
 fr,Y=hmod(B,equations(B),P)
 return B,test(B,Y.astype(np.int64),checks)

def read(n,t):
 B,V=geth(n,t,t-S[n-1],gets())
 G,L=gets().get((n,t),([],np.zeros((0,0),np.int64)))
 return B,V,G,L,samples[n,t]['rank'],samples[n,t]['hw']

def hierarchy():
 assert set(samples)=={(n,t)for n in range(4,11)for t in range((n*S[n-1]+n-3)//(n-2),A[n]+1)}
 data={};checks={}
 for n in range(4,11):
  r0=0
  for t in range((n*S[n-1]+n-3)//(n-2),A[n]+1):
   tic=now();v=samples[n,t]
   B,V=geth(n,t,t-S[n-1],checks)
   G,Q,d=row_record(n,t,v)
   L=modular(Q,d)
   c=V.shape[1];h=v['rank']-r0
   assert c==v['c'] and h==v['hw'] and c-h==len(L)
   assert rk(mm(L,subrows(B,V,G)))==len(L)
   if len(L):
    data[n,t]=(G,Q,d);checks[n,t]=(G,L)
   print('%2d %2d | C %3d  D^hw %3d  D %3d  new %2d   %.2fs'%(n,t,c,h,v['rank'],len(L),now()-tic),flush=True)
   r0=v['rank']
 assert sum(len(L)for _,L in checks.values())==129
 save_rows(data,here/'rows129.json')
 print('PASS: D ranks, upper bounds and exact row functionals')

def exact_eq(n,t,F,B,X,data,new=False):
 idx={a:i for i,a in enumerate(B)}; R=[]
 if not X.size:return np.zeros((0,X.shape[1]),object)
 for k,l in sorted(data):
  if new and (k,l)!=(n,t):continue
  if not new and k>=n:continue
  G,Q,_=data[k,l]
  L=fmpz_mat(Q.tolist())
  for sp in specs(n-k,t-l,F):
   yi=[idx.get(tuple(sorted(g+sp)),-1)for g in G]
   if not yi or max(yi)<0:continue
   z=X[yi].copy();z[np.array(yi)<0]=0
   z*=np.array([(-1)**sum(x>y for x in g for y in sp)for g in G],object)[:,None]
   e=L*fmpz_mat(z.tolist())
   R.extend(primitiverow(a) for a in e.tolist() if any(a))
 return np.array(R,dtype=object).reshape(-1,X.shape[1])

def qrank(M):return fmpz_mat(M.tolist()).rank() if M.size else 0

def quant(n,t,F,data):
 # Use exact integer ranks unless both ranks are already squeezed.
 B=basis(n,t,F);fr,X=exact_hw(B)
 R=exact_eq(n,t,F,B,X,data)
 T=exact_eq(n,t,F,B,X,data,True)
 r=qrank(R)
 RT=np.vstack((R,T))
 q=rk(RT)
 if q<r+len(data.get((n,t),(None,[],None))[1]) and q<len(fr):q=qrank(RT)
 assert r<=q<=len(fr)
 return len(fr)-r,len(fr)-q,q-r

stable={4:3,5:7,6:10,7:12,8:15,9:18,10:21}
def cap_tables():
 data=load_rows();inc=defaultdict(int)
 for n,t in sorted(data):
  d=len(data[n,t][1]); top=min(stable[n],t-S[n-1]);q0=0
  for F in range((2*t+n-1)//n,top+1):
   tic=now();c,h,q=quant(n,t,F,data)
   print('Q %2d %2d %2d | C %3d  D^hw %3d  new %2d   %.2fs'%(n,t,F,c,h,q,now()-tic),flush=True)
   assert q0<=q<=d
   inc[F]+=q-q0;q0=q
  assert q0==d
 r=0
 for F in sorted(inc):
  r+=inc[F];print('cap',F,'total',r)
 assert r==129
 print('PASS: exact dimensions of primitive quotients and stabilization')

@lru_cache(12)
def _solved(n,F,t):
 checks=gets()
 B,X=geth(n,t,F,checks)
 if (n,t)in checks and X.shape[1]:
  G,L=checks[n,t]
  X=mm(X,null(mm(L,subrows(B,X,G))))
 return B,X
def solved(n,F,t,checks=None):return _solved(n,F,t)
def unrestricted(n,t,checks):
 B,X=solved(n,t-S[n-1],t)
 q=[];T=np.eye(X.shape[1],dtype='int64')
 for j in range(0,len(B),256):
  if not T.shape[1]:break
  a=mm(X[j:j+256],T);L=rrows(a);q.extend(j+i for i in L)
  T=mm(T,null(a[L]))
 assert len(q)==X.shape[1]
 return B,X,q

def complete_lower():
 import core
 core.unrestricted=unrestricted;core.solved=solved
 data=load_rows();checks=checks_of(data)
 for n,b,ce in [(4,5,7),(5,8,10),(6,10,12),(7,13,15),(8,15,18),(9,18,21)]:
  for t in range(A[n]+1,n*b//2+1):
   B,X,fr=unrestricted(n,t,checks)
   Y=sgen(n,t,B,fr,checks)
   r=rk(Y)
   assert r==len(fr),(n,t,r,len(fr))
   print('center',n,t,'D^hw',r,flush=True)
  for F in range(b,ce):
   limit=n*F//2 if F==b else A[n]
   for t in range(S[n],limit+1):
    if F>=t-S[n-1]:continue
    u,d,s=quant(n,t,F,data)
    B,V=solved(n,F,t,checks)
    assert d==V.shape[1],(n,t,F,d,V.shape)
    print('seed',n,F,t,d,flush=True)
  for F in range(b+1,ce+1):
   for m in range(A[n]+1,n*F//2+1):
    d,r,c=measure(n,F,m,checks)
    assert d==r,(n,F,m,d,r,c)
    print('grow',n,F,m,d,flush=True)
  _solved.cache_clear()
 print('PASS: last proper body is full D on the caps needed for independence')
if __name__=='__main__':
 run=sys.argv[1:] or ['rows','caps','lower']
 for x in run:{'rows':hierarchy,'caps':cap_tables,'lower':complete_lower}[x]()
