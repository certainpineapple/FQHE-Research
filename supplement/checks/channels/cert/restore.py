"""Recover the missing ninth-body m=72 equations for every closed shell n>=4.
The only physical fluxes used in the proof are F>=23. Two formal polynomial
specializations, 16 and 17, certify mandatory factors in the rank test.
"""
from fuse import *
import fuse as f
from contact import transpose_step
from flint import nmod_poly

def mat72(n,t,F):
 # First calculate highest weights obeying only lower tests and force row zeros using known support.
 assert n>=10
 tic=now();B=basis(n,t,F,S+[113,137])
 if not B:return [],np.zeros((0,0),np.uint16)
 print('support',n,t,F,len(B),flush=True)
 fr,X=hmod(B,equations(B),P);print('der',n,t,X.shape,round(now()-tic,2),flush=True)
 I={b:i for i,b in enumerate(B)}
 K=np.eye(len(fr),dtype=np.int64)
 for k,l in sorted(gets(),reverse=True):
  if k>=10 or l<S[k] or (n==10 and k==9):continue
  G,L=gets()[k,l];eq=[]
  for sp in specs(n-k,t-l,F):
   if k==9 and n>10 and sum(max(21+i-x,0) for i,x in enumerate(sp))<=l-72:continue
   J=[I.get(tuple(sorted(b+sp)),-1)for b in G]
   if max(J)<0: continue
   A=X[J].astype(np.int64)
   A[np.array(J)<0]=0
   A*=np.array([(-1)**sum(x>y for x in b for y in sp)for b in G])[:,None]
   eq.append(mm(L,A))
  if not eq:continue
  V=mm(np.vstack(eq),K)
  K=mm(K,null(V))
  print('  low',k,l,K.shape[1],round(now()-tic,2),flush=True)
  if not K.shape[1]:break
 Z=dchunk(X,K,np.uint16)
 return B,Z
def sp_coeff(n,t,G,B,X,positions,ii=None):
 if ii is None:ii={b:i for i,b in enumerate(B)}
 j=[ii.get(tuple(sorted(g+positions)),-1)for g in G]
 Y=X[j].astype('int64')
 Y[np.array(j)<0]=0
 Y*=np.array([(-1)**sum(x>v for x in g for v in positions)for g in G],np.int64)[:,None]
 return Y
def raised(G,L,a,F):
 if a==0:return G,L
 def prev(h,F):
  return transpose_step(h,F,'U')
 dicts=[]
 for row in L:
  h={b:int(v)for v,b in zip(row,G)if v}
  for t in range(a):h=prev(h,F)
  dicts.append(h)
 W=sorted(set(b for h in dicts for b in h))
 T=np.array([[h.get(b,0)%P for b in W]for h in dicts],np.int64)
 return W,T
@lru_cache(None)
def coefficient(U,a):
 if a==0:return {U:1}
 out=defaultdict(int)
 for i,x in enumerate(U):
  if i<len(U)-1 and U[i+1]==x+1:continue
  V=U[:i]+(x+1,)+U[i+1:]
  for S,h in coefficient(V,a-1).items():out[S]+=-(x+1)*h
 return out
def do9(B,X,t,this,slots=None):
 n=len(B[0]);F=max(b[-1]for b in B)
 ii={b:i for i,b in enumerate(B)}
 m=this
 G,L=gets()[9,m]
 d=m-72
 if slots is None:slots=list(specs(n-9,t-m,F))
 ys=[]
 for x in range(3):
  frames=[raised(G,L,a,(x+144)*pow(9,-1,P)%P)for a in range(d+1)]
  mul=[[1],[x,-1],[2*(x-2)*(x-1),-2*(x-1),1]][d]
  A=[]
  for sp in slots:
   Y=np.zeros((len(L),X.shape[1]),np.int64)
   for a in range(d+1):
    if not mul[a]:continue
    W,T=frames[a]
    for S,h in coefficient(sp,a).items():
     V=sp_coeff(n,t,W,B,X,S,ii)
     Y+=h*mul[a]*mm(T,V)
   A.append(Y%P)
  ys.append(np.array(A,np.int64))
 h0,h1,h2=ys
 u=(h2-2*h1+h0)%P*pow(2,-1,P)%P
 return np.array([h0,(h1-h0-u)%P,u])
def evaluate(A,x):
 return (A[0]+x*A[1]+(x*x%P)*A[2])%P
def interp(Y):
 U=nmod_poly([1],P);V=nmod_poly([0],P);Y=list(map(int,Y))
 j=0
 while Y:
  V+=U*Y[0];j+=1
  U=U*nmod_poly([1-j,1],P)*pow(j,-1,P)
  Y=[(b-a)%P for a,b in zip(Y,Y[1:])]
 return V

def gcd_check(T,r,target):
 # Select actual minors; interpolate each polynomial over F_p and divide the gcd.
 rng=np.random.default_rng(23)
 D=None;cert=[]
 for j in range(20):
  z=evaluate(T,int(rng.integers(8,1100)))
  perm=rng.permutation(z.shape[0]);I=perm[rrows(z[perm])];J=rrows(z[I].T)
  assert len(J)==r
  A=T[:,I][:,:,J]
  g=interp([nmod_mat(evaluate(A,x).tolist(),P).det()for x in range(2*r+1)])
  assert all(int(g(x))==int(nmod_mat(evaluate(A,x).tolist(),P).det())for x in (35,42,87))
  D=g if j==0 else D.gcd(g)
  cert.append(dict(rows=I.tolist(),columns=J,coefficients=[int(z)for z in g.coeffs()]))
  if j and D==target:break
 assert D==target
 print('determinants',len(cert),'reduced gcd',str(D),flush=True)
 return cert

def source():
 B,X,G,L,r,h=read(9,72)
 A=mm(L,subrows(B,X,G));j=rrows(A.T)
 Z=mm(X[:,j],inverse(A[:,j]))
 assert np.array_equal(mm(L,subrows(B,Z,G)),np.eye(8,dtype=np.int64))
 return B,Z

def ten():
 # There are no primary columns at 89 or 90, even with only the four- to eight-body tests.
 for t in (89,90):
  B,X=mat72(10,t,t-71)
  assert X.shape[1]==0
 B,Z=source()
 B0,Y=geth(9,72,18,gets())
 assert rk(triple(B0,Y))==Y.shape[1]==16
 assert B==B0
 print('9/72 all sixteen proper primaries detected by the first fusion',flush=True)
 for t,r in zip(range(71,75),[1,8,18,49]):
  Q,Y=geth(9,t,t-54,gets())
  if t>71:
   G,L=gets()[9,t]
   Y=mm(Y,null(mm(L,subrows(Q,Y,G))))
  assert Y.shape[1]==rk(triple(Q,Y))==r
  print('9',t,'D primary and fusion rank',r,flush=True)
 A,X=mat72(10,91,20)
 assert X.shape[1]==12
 T=np.concatenate([do9(A,X,91,m)[:,0]for m in (73,74)],axis=1)
 assert T.shape==(3,25,12)
 L=gcd_check(T,9,nmod_poly([1],P))
 # At 92 retain all raw rows 72,73,74 and use an independent copy of the anomalous coordinate.
 A,X=mat72(10,92,21)
 assert X.shape[1]==31
 C=[]
 for l in [72,73,74]:
  G,H=gets()[9,l]
  C.append(mm(H,sp_coeff(10,92,G,A,X,(92-l,))))
 C=np.vstack(C)
 assert C.shape==(33,31)and rk(C)==22
 N=null(C.T).T
 assert N.shape==(11,33)
 assert not mm(N,C).any()
 Y=[]
 for x in range(3):
  F=(x+144)*pow(9,-1,P)%P
  V=[np.eye(8,dtype=np.int64)*x*(x-1)%P]
  for r in [1,2]:
   G,H=gets()[9,72+r]
   J,Q=raised(G,H,r,F)
   K=mm(Q,subrows(B,Z,J))
   coeff=-20*(x-1) if r==1 else comb(20,2)
   V.append(K*coeff%P)
  Y.append(mm(N,np.vstack(V)))
 a,b,c=Y;u=(c-2*b+a)%P*pow(2,-1,P)%P
 M=np.array([a,(b-a-u)%P,u])
 assert M.shape==(3,11,8)
 print('10/92 formal ranks at F=16,17',rk(evaluate(M,0)),rk(evaluate(M,9)),flush=True)
 D=gcd_check(M,8,nmod_poly([0,0,0,-9%P,1],P))
 return dict(nine_by_nine=L,eight_by_eight=D)
def term(B,X,t,m,j,u,F,G,L):
 idx={b:i for i,b in enumerate(B)}
 rows=[]
 for row in L:
  d={b:int(a)for b,a in zip(G,row)if a}
  for l in range(j):d=transpose_step(d,F,'U')
  H={b:a for b,a in d.items()if tuple(sorted(b+(u,)))in idx}
  I=[idx[tuple(sorted(b+(u,)))]for b in H]
  A=np.array([v*(-1)**sum(x>u for x in b) for b,v in H.items()],object)
  rows.append(A@X[I])
 return np.array(rows,object)
def exceptional():
 data=load_rows();t=92
 B=basis(10,t)
 fr,X=exact_hw(B)
 print('free',len(fr),flush=True)
 R=exact_eq(10,t,21,B,X,{k:v for k,v in data.items()if k[0]<9})
 print('proper',R.shape,qrank(R),len(fr)-qrank(R),flush=True)
 K=kerint(R)
 assert not np.any(R@K)
 assert K.shape[1]==31 and rk(K)==31
 from flint import fmpz_mat
 H=fmpz_mat(X.tolist())*fmpz_mat(K.tolist())
 V=np.array([primitiverow(v)for v in H.transpose().tolist()],object).T.copy()
 print('primary',V.shape,'bits',max(abs(int(v)).bit_length()for v in V.ravel()),flush=True)
 F=17;x=9
 Y=[]
 for m in (73,74):
  G,L,_=data[9,m]
  p=t-m
  a=term(B,V,t,m,0,p,F,G,L)
  b=term(B,V,t,m,1,p+1,F,G,L)
  if m==73:U=x*a+(p+1)*b
  else:
   c=term(B,V,t,m,2,p+2,F,G,L)
   U=2*(x-2)*(x-1)*a+2*(x-1)*(p+1)*b+(p+1)*(p+2)*c
  Y.extend([primitiverow(q)for q in U])
 M=np.array(Y,object)
 print('F=17 formal rank over Q and modulo P',qrank(M),rk(M),flush=True)
 assert qrank(M)==21

def twelve():
 B,X=mat72(12,138,25)
 assert X.shape==(108508,10)
 G,L=gets()[9,74]
 A,C=[mm(L,sp_coeff(12,138,G,B,X,sp))for sp in [(19,22,23),(20,21,23)]]
 Z=(22*A-20*C)%P
 print('12/138, raw combination',Z.shape,rk(Z),flush=True)
 assert rk(Z)==2
def save_tables():
 base=load_rows(here/'rows64.json')
 short={k:v for k,v in base.items() if k!=(9,72)}
 assert sum(len(q)for g,q,d in short.values())==56
 save_rows(short,here/'rows56.json')
 G,Q,d=base[9,72]
 J=[2,6,7]
 short[9,72]=G,Q[J],[d[i]for i in J]
 for t in [70,71]:
  assert geth(9,t,16,gets())[1].shape[1]==0
 B,V=geth(9,72,16,gets())
 assert V.shape[1]==4 and rk(mm(modular(Q,d)[J],subrows(B,V,G)))==3
 assert not shift(B,list(specs(9,73,16)),V.astype('int64'),16).any()
 print('N=9 F=16 primaries 0,0,4 at t=70,71,72; U16 zero; rows 3,7,8 rank 3',flush=True)
 B,V=geth(9,72,17,gets())
 C=mm(modular(Q,d),subrows(B,V,G))
 assert V.shape[1]==13 and rk(C)==8 and rk(C[J])==3
 print('N=9 F=17 at t=72 proper 13; all rows rank 8; retained rank 3',flush=True)
 assert sum(len(q)for g,q,d in short.values())==59
 save_rows(short,here/'rows59.json')
def run():
 save_tables()
 cert=ten()
 exceptional()
 twelve()
 path=here/'restore_minors.json'
 records=json.dumps(cert,separators=(',',':'))+'\n'
 if path.exists():assert path.read_text('ascii')==records
 else:path.write_text(records,encoding='ascii')
 print('PASS: the ten-electron ranks for all F>=23 and the twelve-electron recovery at t=138')
 print('Run restore6.py for the additional n=5 test.')
if __name__=='__main__':run()
