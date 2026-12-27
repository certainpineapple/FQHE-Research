"""Exact graph checks for sizes 12 and 21. No dependencies."""
from itertools import combinations, permutations
from math import prod, factorial, comb
from functools import cache
P=65521
U=(2,7,6,13,61,8,9,11,44,97)
def max_matchings(edges,n):
 @cache
 def search(V):
  if not V:return [((),())]
  i=V[0]
  res=[(A,(i,)+S) for A,S in search(V[1:])]
  for j in V[1:]:
   if (i,j) in edges:
    res.extend((((i,j),)+A,S)for A,S in search(tuple(v for v in V[1:] if v!=j)))
  m=max(len(A)for A,S in res)
  return [(A,S)for A,S in res if len(A)==m]
 return search(tuple(range(n)))
def check(w,m,d,expected):
 n=len(w)
 assert all(3*w.count(c)==n for c in '012')
 V=range(n)
 K={(i,j):1+int(w[i]==w[j])-int(j-i in (1,n-1))for i,j in combinations(V,2)}
 E={t for t,u in K.items()if not u}
 assert all(sum(u for t,u in K.items() if i in t)==4*n//3-4 for i in V)
 bounds=[]
 for k in (3,4,5,6):
  bounds.append(min(sum(K[e]for e in combinations(I,2))for I in combinations(V,k)))
 assert all(x>=y for x,y in zip(bounds,(1,4,9,14)))
 M=max_matchings(E,n);s=n-2*m
 assert all(len(A)==m for A,S in M)
 val=0;cnt=0
 for pairs,singles in M:
  # The first m centers correspond to all m zero edges of this matching.
  atom=pairs+tuple((i,) for i in singles)
  D={}
  for i,j in combinations(range(m+s),2):
   D[i,j]=sum(K[min(x,y),max(x,y)] for x in atom[i]for y in atom[j])-4*int(j<m)
  assert min(D.values())>=0
  for fused in combinations([e for e,c in D.items()if not c and e[1]<m],d):
   used=set(a for e in fused for a in e)
   if len(used)!=2*d:continue
   cnt+=1
   raw=fused+tuple((i,) for i in range(m+s)if i not in used)
   groups=tuple(tuple(v for j in I for v in atom[j])for I in raw)
   # Read coefficients from the original vertices, including all signs.
   pos={v:i for i,G in enumerate(groups)for v in G}
   index={v:i for i,G in enumerate(atom)for v in G}
   # Use the order before the last coincidence when two old atoms
   # enter one new group. Their four powers cancel after signs are read.
   pref=(-1)**sum(k for (i,j),k in K.items() if (pos[i],index[i])>(pos[j],index[j]))
   H={(i,j):0 for i,j in combinations(range(len(groups)),2)}
   for (x,y),k in K.items():
    i,j=sorted((pos[x],pos[y]))
    if i!=j:H[i,j]+=k
   for i,j in combinations(range(m),2):
    k,l=sorted((pos[pairs[i][0]],pos[pairs[j][0]]))
    if k!=l:H[k,l]-=4
   assert min(H.values())>=0
   for X in permutations(U[:d]):
    for Y in permutations(U[d:m-d]):
     for Z in permutations(U[m-d:m-d+s]):
      z=X+Y+Z
      v=pref*prod((z[j]-z[i])**k for (i,j),k in H.items())
      val+=v
 assert val%P==expected,(w,val%P)
 assert cnt==1 and len(M)==(1 if n==12 else 3)
 print('block',n,'orders',bounds,'matchings',len(M),'two-stage choices',cnt,'residue',val%P,'mod',P)
def full():
 assert __debug__
 check('010112122020',6,3,42706)
 check('001010101121220212202',10,4,50402)
 for n in range(18,22):assert any((n-7*b)%4==0 and n>=7*b for b in range(4))
 print('All graph checks passed.')
if __name__=='__main__':full()
