"""Reconstruct the entire unbounded integer Y for the two original B operators.
All determinants are recovered, including basis changes and the full high-orbital rows.
Uses the proved dimension bounds of local.py and integer CRT with a priori bounds.
"""
import local
import core
from local import *
def setprime(p):
 core.P=p
 local.P=p
 globals()['P']=p

def primes16():
 for p in range(65521,60000,-2):
  if all(p%j for j in range(3,isqrt(p)+1,2)):yield p

def p1(B,X,C):
 pos={b:i for i,b in enumerate(B)}
 V=np.zeros((len(C),X.shape[1]),np.int32)
 for i,b in enumerate(C):
  for j,a in enumerate(b):
   if a>0 and (j==0 or b[j-1]+1<a):
    m=pos.get(b[:j]+(a-1,)+b[j+1:])
    if m is not None:V[i]+=X[m]
 return V.astype(np.int64)%P

def primary_span(k,t):
 A=gets()
 X=None
 for m in range(S[k],t+1):
  C,Q=geth(k,m,m-S[k-1],A)
  if (k,m) in A:
   G,L=A[(k,m)]
   Q=mm(Q,null(mm(L,subrows(C,Q,G))))
  if Q.shape[1]!=samples[k,m]['hw']:raise ValueError('unlucky prime, highest weights')
  Y=Q if X is None else np.column_stack([p1(B,X,C),Q])
  B,X=C,Y
 return B,X

def generate(k,t,directory=here):
 start=now();origin=P
 G=[tuple(b) for b in samples[k,t]['G']]
 labels=basis(k,t)
 V=coef(k,t,G)
 rows=rrows(V)
 cols=rrows(V[rows].T)
 assert len(rows)==len(cols)==samples[k,t]['rank']
 targets=V[rows][:,cols]
 indices={b:i for i,b in enumerate(labels)}
 I=[indices[G[j]]for j in rows]
 print('samples',k,t,len(labels),V.shape,len(cols),'s',round(now()-start,2),flush=True)
 bound=factorial(k)**2*(2*k-2)**(2*k)
 assert bound<2**127
 residues=[];modulus=1
 for p in primes16():
  setprime(p)
  try:
   B,W=primary_span(k,t)
   assert B==labels and W.shape==(len(labels),len(cols))
   M=nmod_mat(W[I].tolist(),p)
   if M.rank()!=len(cols):raise ValueError('unlucky prime, pivot')
   T=np.array((M.inv()*nmod_mat((targets%p).astype('int64').tolist(),p)).tolist(),np.int64)
   out=mm(W,T)
   assert np.array_equal(subrows(B,out,G),(V[:,cols]%p).astype('int64'))
  except (ValueError,ZeroDivisionError) as exc:
   print('skipped',p,str(exc),flush=True);continue
  print('prime',p,'bits',modulus.bit_length(),'s',round(now()-start,2),flush=True)
  if modulus>2*bound:
   last=out.copy()
   break
  modulus*=p
  residues.append((p,out.astype(np.uint16)))
 else:raise ValueError('not enough good primes')
 # Use independent final prime for a mismatch check. It is not part of the CRT.
 final=p
 setprime(origin)
 weights=[modulus//p*pow(modulus//p,-1,p)for p,_ in residues]
 low=np.empty(W.shape,np.uint64);high=np.empty(W.shape,np.int64);bits=0
 for j in range(0,len(labels),180):
  J=slice(j,j+180)
  m=sum(a*r[J].astype(object) for a,(_,r)in zip(weights,residues))
  z=(m+modulus//2)%modulus-modulus//2
  assert np.max(np.abs(z))<=bound
  assert np.array_equal((z%final).astype(np.int64),last[J])
  low[J]=(z%2**64).astype(np.uint64)
  high[J]=(z//2**64).astype(np.int64)
  bits=max(bits,int(np.max(np.abs(z))).bit_length())
 # Additional direct probes away from the selected output rows.
 used=set(G)
 test=[j for j,b in enumerate(labels) if b not in used and b[2]==2]
 J=[test[0],test[len(test)//2],test[-1]]
 D=coef(k,t,[labels[j]for j in J])[:,cols]
 assert np.array_equal(high[J].astype(object)*(1<<64)+low[J].astype(object),D)
 h=directory/f'Y{k}_{t}.npz'
 np.savez_compressed(h,lo=low,hi=high,labels=np.array(labels,np.int16),columns=np.array(cols,np.int32),
                     powers=np.array([ops(k,t)[i]for i in cols],np.int16))
 print('PASS: all integer coefficients',h.name,low.shape,'max bits',bits,'primes',len(residues),'time',round(now()-start,2),flush=True)

if __name__=='__main__':
 for n in map(int,sys.argv[1:] or [9,10]):generate(n,{9:72,10:95}[n])
