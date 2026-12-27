"""A single nested family of minimal tests for ker(B9+B10) at every flux.
Only uses determinant and translation data, no choices of physical eigenvectors.
"""
from original import *
import gzip
def nC(k,m,b):
 if 2*m>k*b:return 0
 return primary(k,b,m) if k==9 else c10(b,m)
def nD(k,m,b):
 return 0 if m<S[k]else dhw(k,b,m)
def basis_of_dual(k,m,F):
 # With descending last orbital, the free coordinates of largest-index pivots
 # provide nested bases for the highest-weight spaces of all smaller caps.
 B=sorted(specs(k,m,F),key=lambda b:-b[-1])
 free,X=hmod(B,equations(B),P)
 assert len(free)==primary(k,F,m)
 if k==10 and m<=92:
  # One more condition: coefficient of z_last^(m-72) belongs to D9,72.
  from grams import read
  H,Y=read(9)
  idx={b:i for i,b in enumerate(H)}
  pos={b:i for i,b in enumerate(B)}
  M=list(specs(9,72,F))
  W=np.zeros((len(M),9+len(free)),np.int64)
  p=m-72
  for j,b in enumerate(M):
   if b in idx:W[j,:9]=Y[idx[b]]%P
   i=pos.get(tuple(sorted(b+(p,))))
   if i is not None:W[j,9:]=X[i]*(-1)**sum(x>p for x in b)
  K=null(W)[9:]
  assert K.shape[1]==nC(k,m,F)
  free=rrows(mm(X.astype(np.int64),K))
 R=[B[i]for i in free]
 for f in range((2*m+k-1)//k,F+1):
  assert sum(b[-1]<=f for b in R)==nC(k,m,f),(k,m,f)
 return R
def differentiation(k,m):
 seq=ops(k,m)
 if m==S[k]:return np.zeros((0,len(seq)),object)
 H=[tuple(b)for b in samples[k,m-1]['G']]
 Z=coef(k,m-1,H)
 lookup={a:j for j,a in enumerate(ops(k,m-1))}
 A=np.zeros((len(lookup),len(seq)),object)
 for i,col in enumerate(seq):
  for j,(d,r)in enumerate(col):
   if d+r==0:continue
   q=col[:j]+((d-1,r),)+col[j+1:]
   if len(set(q))<k:continue
   s=(-1)**sum(a>b for j,a in enumerate(q)for b in q[j+1:])
   A[lookup[tuple(sorted(q))],i]+=s*(d+r)
 return Z@A
def extended(k,m,F,R):
 # At F>=F*, the quotient stabilizes before D itself. Adjoin high coordinates
 # detecting the remaining part of the allowed space.
 h=nD(k,m,m-S[k-1]);d=h-nD(k,m,F)
 if not d:return R
 B,X=solved(k,m-S[k-1],m)
 ii=sorted([j for j,b in enumerate(B)if b[-1]>F],key=lambda j:-B[j][-1])
 high=[B[ii[j]]for j in rrows(X[ii])]
 assert len(high)==d
 return high+R
def supported(b):
 k=len(b);t=sum(b);F=t-S[k-1]
 return all(sum(b[:i])>=max(S[i],t-(k-i)*F+S[k-i])for i in range(1,k))
def rowvals(k,m,B):
 # B can contain labels outside the possible support of D.
 A=np.zeros((len(B),len(ops(k,m))),object)
 ii=[j for j,b in enumerate(B)if supported(b)]
 A[ii]=coef(k,m,[B[j]for j in ii])
 return A
def chart(k,m,B):
 if m<S[k]:return [],[[b,1,[]]for b in B]
 dt=differentiation(k,m)
 U=dt[rrows(dt)]
 r=samples[k,m]['rank'];h=samples[k,m]['hw']
 assert U.shape[0]==r-h
 T=rowvals(k,m,B)
 ix=rrows(np.vstack((U,T)))
 assert len(ix)==r and ix[:r-h]==list(range(r-h))
 J=[int(j-r+h)for j in ix[r-h:]]
 assert len(J)==h
 H=[B[j]for j in J]
 W=np.vstack((U,T[J]))
 c=rrows(W.T)
 assert len(c)==r
 good=[i for i in range(len(B)) if i not in J]
 nonzero=[i for i in good if T[i].any()]
 out={i:[B[i],1,[]]for i in good}
 if nonzero:
  L=fmpz_mat(W[:,c].tolist())
  R=fmpz_mat(T[nonzero][:,c].tolist())
  Q=fmpq_mat(L.transpose()).solve(fmpq_mat(R.transpose())).transpose()
  # Verify all determinant columns on the nose, including the nonpivot columns.
  assert Q*fmpq_mat(fmpz_mat(W.tolist()))==fmpq_mat(fmpz_mat(T[nonzero].tolist()))
  for i,a in zip(nonzero,Q.tolist()):
   v=a[r-h:]
   den=lcm(*(int(z.denominator)for z in v))
   vals=[-int(z*den)for z in v]
   assert den%P and gcd(den,*vals)==1
   row=[[j,v]for j,v in enumerate(vals)if v]
   assert all(H[j][-1]>=B[i][-1]for j,v in row)
   out[i]=[B[i],den,row]
 return H,[out[i]for i in good]
def make(k,m):
 t0=now()
 top=m-comb(8,2) if k==9 else max(20,m-73)
 low=(2*m+k-1)//k
 R=basis_of_dual(k,m,top)
 U=extended(k,m,top,R)
 H,out=chart(k,m,U)
 assert {b for b,x,W in out}|set(H)==set(U)
 assert len(set(U))==len(U)==nC(k,m,max(top,m-S[k-1]))
 for F in range(low,max(top,m-S[k-1])+1):
  assert sum(b[-1]<=F for b in U)==nC(k,m,F)
  assert sum(b[-1]<=F for b in H)==nD(k,m,F)
  assert sum(b[-1]<=F for b,x,W in out)==nC(k,m,F)-nD(k,m,F)
 rec=dict(k=k,m=m,pole={9:72,10:95}[k],pivots=H,rows=out[::-1])
 print('flag',k,m,'cap',top,'all',len(U),'allowed',len(H),'extra',len(out),'multi-coordinate',sum(bool(q) for b,x,q in out),'seconds',round(now()-t0,2),flush=True)
 return rec
def run():
 records=[]
 for k,a,b in [(9,36,72),(10,91,95)]:
  for m in range(a,b+1):records.append(make(k,m))
 for F in range(8,60):
  n9,n10,E=counts(F)
  act=sum(sum(b[-1]<=F for b,z,v in r['rows'])for r in records if r['k']*F-r['pole']>=r['m'])
  assert act==n9+sum(E)
 assert sum(len(s['rows'])for s in records)==9432
 path=here/'old_rows.json.gz'
 data=json.dumps(records,separators=(',',':'))
 if path.exists():
  with gzip.open(path,'rt',encoding='ascii')as f:assert f.read()==data
 else:
  with gzip.open(path,'wt',encoding='ascii')as f:f.write(data)
 print('PASS: one nested set of 9432 exact tests, minimal at every F with the indicated cutoffs')
if __name__=='__main__':run()
