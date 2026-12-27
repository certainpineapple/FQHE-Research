"""Contain all ordinary triple-vanishing polynomials of degree >=9 (centered) in 5-person D."""
from exact_eval import *
from itertools import combinations_with_replacement
def formal_ti(k,e):
 a=labels(k,e);b=index(k,e-1)
 V=[[0]*len(a)for _ in b]
 for j,S in enumerate(a):
  for i,(d,r)in enumerate(S):
   if d+r==0:continue
   new=S[:i]+((d-1,r),)+S[i+1:]
   if len(set(new))==k:V[b[tuple(sorted(new))]][j]+=sign(new)*(d+r)
 A=f.fmpz_mat(V)
 X,r=A.nullspace()
 Y=[list(map(int,c))for c in X.transpose().tolist()[:r]]
 cols=[]
 for x in Y:
  g=gcd(*x)
  cols.append([(i,a//g) for i,a in enumerate(x)if a])
 return cols
def ti_apply(R,V):
 return [qsum(R[i]*x for i,x in row)for row in V]
def generic_points(d,seed):
 m=[(a,b,d-a-b) for a in range(d+1) for b in range(a,d-a+1) if b<=d-a-b]
 perms=[list(set(permutations(x)))for x in m]
 X=list(points(3,len(m)+10,seed))
 R=[[sum(prod(pow(x,v,pr)for x,v in zip(z,a))for a in L)%pr for L in perms]for z in X]
 M=nmod_mat(R,pr).transpose()
 A,r=M.rref()
 assert r==len(m)
 return [X[next(i for i,x in enumerate(row)if x)]for row in A.tolist()[:r]]
def recover_null(R,rank,wanted):
 I,J=select(R)
 assert len(I)==rank,(len(I),rank)
 # Check every entry in nonpivot rows by polynomial elimination at selected columns.
 B=[[R[i][j]for j in range(len(R[0]))]for i in I]
 B+=[r[:] for i,r in enumerate(R)if i not in I]
 prev=Z(1)
 for i,j in enumerate(J):
  t=next(a for a in range(i,rank)if B[a][j])
  B[t],B[i]=B[i],B[t]
  v=B[i][j]
  for a in range(i+1,len(B)):
   u=B[a][j]
   for b in range(len(B[0])):
    if b in J[:i+1]:continue
    w=v*B[a][b]-u*B[i][b]
    if i:
     w,re=divmod(w,prev);assert not re
    B[a][b]=w
   B[a][j]=Z(0)
  prev=v
 assert all(not any(r)for r in B[rank:]),'extra independent row'
 print('upper rank',rank,'deficit',len(R[0])-rank,'target',wanted,flush=True)
def verify(d):
 tm=perf_counter()
 e=d-6;V=formal_ti(5,e)
 X=generic_points(d+5,1422)
 P=[clear(ti_apply(value_AC(5,e,'p',(0,)+x),V)) for x in X]
 W=[clear(ti_apply(value_W0(5,e,(1,i)),V)) for i in range(2,d+3)]
 D=[clear(ti_apply(Value(x).values(e),V))for x in points(5,30,3221)]
 I,J=select(P+W+D)
 r=len(I);k=len(select(P+W)[0])
 print('d,TI columns',d,len(V),'selected ranks P,PW,D',len(select(P)[0]),k,r,'elapsed',round(perf_counter()-tm,1),flush=True)
 assert r-k==d-8
 recover_null([[row[j] for j in J]for row in P+W],k,d-8)
 g=det_poly([[ (P+W+D)[i][j]for j in J]for i in I])
 print('lower rank',r,'det degree',g.degree(),'roots>=3',[int(y)for y,t in g.roots()if y>=3],flush=True)
 checkpoly(g)
if __name__=='__main__':
 for d in (9,10):verify(d)
