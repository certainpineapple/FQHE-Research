"""Local linear systems for the closed-shell proof.
Use only through a driver that supplies an isolated temporary directory.
All long matrix products are in chunks of exact bounded integers.
"""
from local import *
import local as local_module
gets=lru_cache(1)(local_module.gets)
cache=None
def triple(B,X,th=None):
 if th is None:
  return X[np.array([b[2]==2 for b in B],bool)]
 from collections import defaultdict
 R=defaultdict(lambda:np.zeros(X.shape[1],np.int64))
 for b,x in zip(B,X):
  if sum(b[-3:])<th:continue
  for i,j,k in combinations(range(len(b)),3):
   a,c,d=b[i],b[j],b[k]
   if a+c+d<th:continue
   u=b[:i]+b[i+1:j]+b[j+1:k]+b[k+1:]
   R[u]+=x*((c-a)*(d-a)*(d-c)*(-1)**(i+j+k))
 return np.array(list(R.values()),np.int64).reshape(-1,X.shape[1])%P
def e2(B,X):
 R=[i for i,b in enumerate(B) if b[2]==2]
 return triple([B[i][3:] for i in R],X[R],3)

s=S+[113,137]
from collections import defaultdict
def dchunk(X,T,dtype=np.int32):
 y=np.empty((len(X),T.shape[1]),dtype=dtype)
 for j in range(0,len(X),1000):
  y[j:j+1000]=mm(X[j:j+1000],T)
 return y
def getC(n,t,F,regenerate=False):
 file=cache/f'big_{n}_{t}_{F}.npz'
 if file.exists() and not regenerate:
  data=np.load(file)
  return [tuple(b)for b in data['B'].tolist()],data['X']
 t0=now();B=basis(n,t,F,s)
 print('basis',n,t,F,len(B),flush=True)
 eq=equations(B);fr,Y=hmod(B,eq,P)
 del eq
 print('primary',t,Y.shape,round(now()-t0,3),flush=True)
 idx={b:i for i,b in enumerate(B)}
 Q=np.eye(Y.shape[1],dtype='int64')
 checks=gets()
 for key in sorted([a for a in checks if a[0]<=9 and a[1]>=S[a[0]]],reverse=True):
  k,l=key
  G,L=checks[key]
  row=[]
  for sp in specs(n-k,t-l,F):
   if n-k>=4 and any(sum(sp[:j])<s[j] for j in range(4,n-k+1)):continue
   J=[idx.get(tuple(sorted(a+sp)),-1)for a in G]
   if max(J)<0:continue
   Z=Y[J].astype(np.int64); Z[np.array(J)<0]=0
   Z*=np.array([(-1)**sum(x>z for x in a for z in sp)for a in G])[:,None]
   row.append(mm(L,Z))
  if row:
   M=mm(np.vstack(row),Q)
   if np.any(M):
    Q=mm(Q,null(M));print('   ',key,'new',Q.shape[1],round(now()-t0,2),flush=True)
 Z=dchunk(Y,Q,np.uint16)
 del Y
 np.savez(file,B=np.asarray(B,dtype=np.int8),X=Z)
 return B,Z
def highchecks(B,X,n,t,F,checks=None):
 # on primary spaces all t slices of degree listed. 
 if checks is None:checks=gets()
 idx={b:i for i,b in enumerate(B)}
 out={}
 for l in [93,94,95]:
  G,L=checks[(10,l)]
  row=[]
  for sp in specs(n-10,t-l,F):
   J=[idx.get(tuple(sorted(a+sp)),-1)for a in G]
   if max(J)<0:continue
   Z=X[J].astype(np.int64); Z[np.array(J)<0]=0
   Z*=np.array([(-1)**sum(x>z for x in a for z in sp)for a in G])[:,None]
   Y=mm(L,Z)
   if Y.any():row.append((sp,Y))
  out[l]=row
 return out

def h11(t):return getC(11,t,25 if t==118 else t-91)
def lookupraise(B,X,G):
 # multiply by sum z
 from collections import defaultdict
 i={m:l for l,m in enumerate(B)}
 Z=np.zeros((len(G),X.shape[1]),np.int32)
 for l,m in enumerate(G):
  for j,p in enumerate(m):
   if p and (not j or m[j-1]<p-1):
    a=i.get(m[:j]+(p-1,)+m[j+1:])
    if a is not None:Z[l]+=X[a]
 return (Z%P).astype('uint16')
def hprop(t):
 # 11-particle space at t with primitive columns ordered by h
 fn=cache/f'prop{t}.npz'
 if fn.exists():
  data=np.load(fn);return data['H'].tolist(),[tuple(b)for b in data['B'].tolist()],data['V']
 Q,X=h11(t)
 if t==113:H=[t]*X.shape[1]
 else:
  H,B,V=hprop(t-1)
  Y=lookupraise(B,V,Q)
  H=H+[t]*X.shape[1]; X=np.hstack((Y,X))
 print('prop',t,len(Q),len(H),flush=True)
 np.savez(fn,H=H,B=np.array(Q,dtype=np.int8),V=X)
 return H,Q,X
def high(t,F):
 # translation invariance and cap force high single coefficients; use h=t-24 component
 Fmin=24;H,B,V=hprop(t-24);sl=np.asarray(H)>=t-F
 H=np.asarray(H)[sl];d=len(H)
 vec={};unc={}
 for j,p in enumerate(range(24,F+1)):
  if t-p<113:continue
  u=t-p
  if j==0:X=V;G=B
  else:_,G,X=hprop(u)
  loc=H<=u
  lead=H[loc]
  coeff=np.array([pow(-11,j,P)*comb(t-24-q,j)*pow(comb(p,j),-1,P)%P for q in lead],np.int64)
  R=np.flatnonzero(np.array([m[-1]>=24 for m in G]))
  Z=np.zeros((len(R),d),np.int64)
  Z[:,loc]=X[R,X.shape[1]-len(lead):]*coeff[None,:]%P
  for i,z in zip(R,Z):
   if not np.any(z):continue
   b=G[i]
   if b[-1]>F or p in b:vec[(p,b)]=z;continue
   # count all possible choices of distinguished high slot
   key=tuple(sorted(b+(p,)));w=z*((-1)**sum(y>p for y in b))
   if key not in unc:unc[key]=[w,1]
   else:
    vec[(p,b)]=w-unc[key][0];unc[key][1]+=1
 for b,(w,n)in unc.items():
  if n!=sum(y>=24 for y in b):vec[b]=w
 return H,np.array(list(vec.values()),np.int64).reshape(-1,d)%P

def calc(t,F):
 H,R=high(t,F)
 Q=null(R)
 print('high degrees',t,F,R.shape,Q.shape,flush=True)
 np.savez(cache/f'qhi_{t}_{F}.npz',H=H,Q=Q)

jj=ct.CDLL(str(here/('joint.dll' if sys.platform=='win32' else 'joint.so')))
def bound(f,args):
 f.argtypes=args;f.restype=None
S16=np.ctypeslib.ndpointer(np.uint16,flags='C_CONTIGUOUS')
bound(jj.initspace,[ct.c_int,ct.c_int,I])
bound(jj.indexspace,[ct.c_int,I,I]);bound(jj.showspace,[ct.c_int,O])
bound(jj.complete,[ct.c_int,ct.c_int,ct.c_int,I,S16,S16,S16])
bound(jj.release,[])
def joint(n,b,t,G,Y):
 assert Y.ndim==2
 counts=np.empty(n*b+1,np.int32)
 jj.initspace(n,b,counts)
 ids=np.empty(len(G),np.int32)
 jj.indexspace(len(G),np.ascontiguousarray(G,np.int32),ids)
 assert len(set(ids))==len(G) and all(sum(g)==t-1 for g in G)
 Z=np.empty((counts[t],Y.shape[1]),np.uint16);R=np.empty((counts[t-1],Y.shape[1]),np.uint16)
 jj.complete(t,Y.shape[1],len(G),ids,np.ascontiguousarray(Y,np.uint16),R,Z)
 jj.release()
 H=list(specs(n,t,b))
 assert len(H)==len(Z)
 return H,Z,R
def cppcheck():
 for n,b in [(4,7),(6,9)]:
  for t in [n*b//2+1,n*b//2+3]:
   B=list(specs(n,t,b));C=list(specs(n,t-1,b));D={a:i for i,a in enumerate(C)}
   d=35
   X=np.random.default_rng(384).integers(0,P,size=(len(B),d),dtype=np.int64)
   Y=np.zeros((len(C),d),np.int64)
   for i,a in enumerate(B):
    for j,x in enumerate(a):
     if x and (not j or a[j-1]<x-1):Y[D[a[:j]+(x-1,)+a[j+1:]]]-=x*X[i]
   H,Z,R=joint(n,b,t,C,Y%P)
   assert B==H and not R.any() and np.array_equal(Z,X)
 print('small identity passed',flush=True)
def rightnull(Y,T=None):
 if T is None:T=np.eye(Y.shape[1],dtype='int64')
 for j in range(0,len(Y),400):
  if not T.shape[1]:break
  Z=mm(Y[j:j+400],T)
  if Z.any():T=mm(T,null(Z))
 return T
def highrows(t,F,H):
 rows={}
 for j,p in enumerate(range(24,F+1)):
  if t-p<113:continue
  u=t-p
  hh,G,X=hprop(u)
  loc=H<=u
  lead=H[loc]
  coeff=np.array([pow(-11,j,P)*comb(t-24-q,j)*pow(comb(p,j),-1,P)%P for q in lead],np.int64)
  Z=X[:,X.shape[1]-len(lead):]
  # keep largest exponent only
  i=[h for h,b in enumerate(G) if b[-1]<p]
  yield p,[G[h] for h in i],Z[i],loc,coeff
def high_to_cols(t,F,H,Q):
 for p,G,X,loc,co in highrows(t,F,H):
  A=dchunk(X,co[:,None]*Q[loc]%P,np.uint16)
  yield [g+(p,)for g in G],A
def getlo(t,F,cachefull=True):
 t0=now()
 fn=cache/f'joint_{t}_{F}.npz'
 if fn.exists():
  M=np.load(fn)
  return [tuple(b)for b in M['B'].tolist()],M['X'],M['Q']
 fp=cache/f'qhi_{t}_{F}.npz'
 if not fp.exists():calc(t,F)
 U=np.load(fp);H=U['H'];Q=U['Q']
 # f_{24} at index<23 determines RHS, Q already accounts for high consistency
 p,G,X,loc,co=next(highrows(t,F,H));assert p==24
 J=[i for i,g in enumerate(G)if g[-1]<23]
 E=[G[i]+(23,)for i in J]
 Y=dchunk(X[J],Q*24%P,np.uint16)
 LO,Z,R=joint(12,23,t,E,Y)
 print('lo',t,F,len(E),Z.shape,round(now()-t0,3),flush=True)
 K=rightnull(R); Q=mm(Q,K)
 print('joint',K.shape,round(now()-t0,3),flush=True)
 del R
 Y=dchunk(Z,K,np.uint16)
 del Z
 I=[i for i,u in enumerate(Y)if np.any(u)]
 B=[LO[i]for i in I]
 Y=Y[I]
 if cachefull:
  A=[Y]
  for G,W in high_to_cols(t,F,H,Q):
   B.extend(G);A.append(W)
  Y=np.vstack(A)
  np.savez(fn,B=np.array(B,np.int8),X=Y,Q=Q)
 return B,Y,Q

def synd(B,X,n,t,F,checks):
 idx={b:i for i,b in enumerate(B)}
 d=X.shape[1]
 Z=np.eye(d,dtype=np.int64)
 p0=now()
 for k,l in sorted(checks,reverse=True):
  if k>=n or k>9 or l<S[k]:continue
  G,L=checks[k,l]
  M=[]
  for sp in specs(n-k,t-l,F):
   if n-k>=4 and any(sum(sp[:j])<s[j]for j in range(4,n-k+1)):continue
   J=[idx.get(tuple(sorted(a+sp)),-1)for a in G]
   if max(J)<0:continue
   U=X[J].astype(np.int64);U[np.array(J)<0]=0
   U*=np.array([(-1)**sum(x>z for x in a for z in sp) for a in G])[:,None]
   A=mm(L,U)
   if A.any():M.append(A)
  if M:
   a=mm(np.vstack(M),Z)
   if a.any():
    Z=mm(Z,null(a))
    print('  ',k,l,len(M),Z.shape[1],round(now()-p0,2),flush=True)
 return Z
def assemble(t,F):
 B,X,_=getlo(t,F)
 fn=cache/f'syn_{t}_{F}.npz'
 if fn.exists():
  data=np.load(fn);return B,X,data['K'],{m:data[str(m)] for m in [93,94,95]}
 print('loaded',t,F,X.shape,flush=True)
 checks=gets()
 I=np.array([all(sum(b[:i])>=max(s[i],t-(12-i)*F+s[12-i]) for i in range(4,12))for b in B])
 K=rightnull(X[~I])
 print('base',K.shape[1],flush=True)
 # Support limitations: high terms inserted without testing 12 group. Apply every raw local test.
 H=synd(B,X,12,t,F,checks)
 K=mm(H,rightnull(mm(X[~I],H)))
 M=highchecks(B,X,12,t,F,checks)
 data={m:np.asarray([mm(Y,K)for _,Y in M[m]])for m in (93,94,95)}
 np.savez(fn,K=K,**{str(m):data[m]for m in data})
 return B,X,K,data

def merge2(B,X):
 r=defaultdict(lambda:np.zeros(X.shape[1],np.int64))
 for h,b in enumerate(B):
  if b[2]!=2:continue
  v=X[h].astype(np.int64);b=b[3:]
  for i,j,k in combinations(range(9),3):
   x,y,z=b[i],b[j],b[k]
   r[b[:i]+b[i+1:j]+b[j+1:k]+b[k+1:]]+=v*((y-x)*(z-y)*(z-x)*(-1)**(i+j+k))
 return {k:(v%P).astype(np.int32) for k,v in r.items()}
def e3n(B,X,Q):
 # E3: take first at 0, second at 1, the third free
 if not Q.shape[1]:return Q
 R=merge2(B,dchunk(X,Q,np.uint16))
 T=defaultdict(lambda:np.zeros(Q.shape[1],np.int64))
 for b,x in R.items():
  v=x.astype(np.int64)
  if not v.any():continue
  for i,j,k in combinations(range(6),3):
   a,c,d=b[i],b[j],b[k]
   label=b[:i]+b[i+1:j]+b[j+1:k]+b[k+1:]+(a+c+d,)
   T[label]+=v*((c-a)*(d-a)*(d-c)*(-1)**(i+j+k))
 M=np.asarray(list(T.values()),np.int64)%P
 return mm(Q,rightnull(M))
def initial(t,F):
 kh=cache/f'e3_{t}_{F}.npy'
 if kh.exists():return np.load(kh)
 B,X,K,U=assemble(t,F);t0=now()
 # S >= t-73 => remaining 9 in <=73, E2 injective
 th=t-73
 ii=[i for i,b in enumerate(B) if sum(b[-3:])>=th]
 Y=triple([B[i]for i in ii],X[ii].astype(np.int32),th)
 Q=rightnull(Y,K)
 print('triple',t,F,K.shape,Q.shape,round(now()-t0,2),flush=True)
 Q=e3n(B,X,Q)
 print('e3',t,F,Q.shape,round(now()-t0,2),flush=True)
 np.save(kh,Q)
 return Q

def trirow(B,X):
 R=defaultdict(lambda:np.zeros(X.shape[1],np.int64))
 for b,x in zip(B,X):
  for i,j,k in combinations(range(len(b)),3):
   a,c,d=b[i],b[j],b[k]
   u=b[:i]+b[i+1:j]+b[j+1:k]+b[k+1:]
   R[u]+=x*((c-a)*(d-a)*(d-c)*(-1)**(i+j+k))
 return R
def ordertest(B,X,K,a0,a1):
 # all q_{j,0} and q_{j,1} on the T_{n-3,1} image
 ii=[i for i,b in enumerate(B)if b[2]==2]
 P0=[B[i][3:]for i in ii]
 V=mm(X[ii],K)
 D0=trirow(B,mm(X,K))
 Q=np.eye(V.shape[1],dtype=np.int64)
 for j,h in enumerate(a0):
  if h<0 or j==0:continue
  Y=[v for b,v in D0.items()if sum(b[:j])<h+comb(j,2)]
  if not Y:continue
  Q=mm(Q,null(mm(np.array(Y)%P,Q)))
  print('q',j,0,h,'left',Q.shape[1],flush=True)
 for j,h in enumerate(a1):
  if j==0:continue
  Y=[i for i,b in enumerate(P0)if sum(b[:j])<h+comb(j,2)+7*j]
  if not Y:continue
  Q=mm(Q,null(mm(V[Y],Q)))
  print('q',j,1,h,'left',Q.shape[1],flush=True)
 return mm(K,Q)

def inverse(Y):
 return np.asarray(nmod_mat((Y%P).astype('int64').tolist(),P).inv().tolist(),np.int64)
@lru_cache(None)
def coord(t):
 B,V,G,L,r,h=read(10,t)
 ids={b:i for i,b in enumerate(B)}
 R=mm(L,V[[ids[a]for a in G]])
 return B,V,ids,G,L,R
def tm(t,a):
 # rows L_t taken on e_1^a, U1, W1, W2 and p2 of legal highest at t-a
 G,L=coord(t)[3:5];B,V,I,_,_,R=coord(t-a)
 piv=rrows(R.T)
 X=mm(V[:,piv],inverse(R[:,piv]))
 U=np.zeros((len(G),len(piv)),np.int64)
 A=np.zeros_like(U);C=np.zeros_like(U)
 j=t-a
 for i,b in enumerate(G):
  if a==1:
   for h,x,s0 in contrib(b,1):
    k=I.get(h)
    if k is not None:
     U[i]+=s0*X[k]; A[i]+=s0*(10*x-2*j)*X[k]
  elif a==2:
   for g,x,s0 in contrib(b,1):
    for h,y,s1 in contrib(g,1):
     k=I.get(h)
     if k is not None:
      U[i]+=s0*s1*X[k];A[i]+=s0*s1*(3*j-30*y)*X[k];C[i]-=s0*s1*X[k]
   for h,x,s0 in contrib(b,2):
    k=I.get(h)
    if k is not None:
     A[i]+=s0*100*x*X[k];C[i]+=s0*10*X[k]
 return mm(L,U%P),mm(L,A%P),mm(L,C%P)
@lru_cache(None)
def transport():
 return tm(94,1),tm(95,1),tm(95,2)
def diffsp(M,b,d):
 # total derivative of a cluster coefficient is minus spectator derivative
 if d==0:return M[b]
 z=0
 for j,v in enumerate(b):
  if j+1<len(b) and v+1==b[j+1]:continue
  c=b[:j]+(v+1,)+b[j+1:]
  if d==1 and c not in M:continue
  z=z-(v+1)*diffsp(M,c,d-1)
 return z%P

def pure_data(n,t,F,B,X,K=None):
 M=highchecks(B,X,n,t,F)
 C={h:{a:mm(Z,K)if K is not None else Z for a,Z in M[h]}for h in M}
 col=K.shape[1] if K is not None else X.shape[1]
 T1,T2,T3=transport()
 w1,w2,p2=T1[1],T2[1],T3[2]
 out={}
 for l in [94,95]:
  for b in specs(n-10,t-l,F):
   D=diffsp(C[l-1],b,1)
   d=15 if l==94 else 25
   if np.isscalar(D):D=np.zeros((d,col),np.int64)
   if l==94:
    Z=mm(T1[0],D)*pow(10,-1,P)%P
    Y=(C[l].get(b,0)-Z)%P
    M=mm(w1,D)*pow(10,-1,P)%P
    U=[Y,M]
   else:
    J=diffsp(C[93],b,2)
    if np.isscalar(J):J=np.zeros((15,col),np.int64)
    Z=(mm(T2[0],D)*pow(10,-1,P)+mm(T3[0],J)*pow(200,-1,P))%P
    Y=(C[l].get(b,0)-Z)%P
    M=mm(w2,D)*pow(10,-1,P)%P
    H=mm(mm(w2,w1),J)*pow(200,-1,P)%P
    V=mm(p2,J)*pow(200,-1,P)%P
    U=[Y,M,H,V]
   if Y.any():C[l][b]=Y
   elif b in C[l]:del C[l][b]
   if any(u.any()for u in U):out[(l,b)]=U
 return out

def sixcols(path):
 E=np.load(path/'six27.npz')
 idx=np.flatnonzero((E['B'][:,6]==0)&(E['B'][:,8]==13))
 B=E['B'][idx,:6].astype(np.int32);V=E['X'][idx].astype(np.int64)
 assert B.max()<=17 and V.shape[1]==27
 cap=22
 rows=list(combinations(range(cap+1),6))
 R=np.array(rows,np.int32); masks=np.sum(1<<R,axis=1)
 I={int(m):i for i,m in enumerate(masks)}
 Y=np.zeros((len(masks),27),np.int32)
 np.add.at(Y,[I[int(m)]for m in np.sum(1<<B,axis=1)],V%P)
 Y%=P
 transitions=[]
 for j in range(cap-1,-1,-1):
  s=np.nonzero((masks&(3<<j))==(1<<j))[0]
  dst=[I[int(m)]for m in masks[s]+(1<<j)]
  transitions.append((s,np.array(dst,int)))
 for _ in range(5):
  for u,v in transitions:Y[v]=(Y[v]-Y[u])%P
 return {rows[i]:Y[i]for i in np.flatnonzero(Y.any(axis=1))}
def probe(t,n=1400):
 gen=np.random.default_rng(1984+t)
 out=set()
 while len(out)<n:
  b=np.argpartition(gen.random((6000,26)),12,axis=1)[:,:13]
  out.update(np.sum(1<<b[b.sum(axis=1)==t+25],axis=1).tolist())
 return np.array(sorted(out),np.int32)

def candidate(t):
 B,X,_,_=assemble(t,25)
 Q=initial(t,25)
 return B,dchunk(X,Q,np.uint16)
