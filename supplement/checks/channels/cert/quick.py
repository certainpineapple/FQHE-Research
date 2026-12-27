"""Standard-library arithmetic audit of the exported tables. Rebuilding the spaces requires rebuild.py."""
import json,csv,sys,gzip
from math import comb,factorial,prod,isqrt
from itertools import product
from pathlib import Path
if not __debug__:raise RuntimeError('Do not pass -O')
p=65521
root=Path(__file__).resolve().parent
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
def read(name):return json.loads((root/name).read_text('utf-8'))
def mat(A):
 a=[[x%p for x in row]for row in A]
 r,c=len(a),len(a[0]);d=1;t=0
 for j in range(c):
  i=next((i for i in range(t,r) if a[i][j]),None)
  if i is None:continue
  if i!=t:a[t],a[i]=a[i],a[t];d=-d
  h=a[t][j];d=d*h%p;inv=pow(h,-1,p)
  for i in range(t+1,r):
   if a[i][j]:
    z=a[i][j]*inv%p
    for k in range(j,c):a[i][k]=(a[i][k]-z*a[t][k])%p
  t+=1
 return t,d if t==r==c else 0
def coef(a,b,x):return [[(u+x*v)%p for u,v in zip(f,g)] for f,g in zip(a,b)]
def minors():
 assert all(p%i for i in range(2,isqrt(p)+1))
 s=read('minors64.json')
 assert mat(s['pure'])[0]==3 and mat(s['zero'])[0]==0
 assert mat(s['thirteen'])==(4,41302) and s['twelve']==[[40472]]
 A,B=s['eleven_const'],s['eleven_linear']
 assert len(A)==len(B)==3 and not any(B[2])
 for x in range(-3,5):
  assert mat(coef(A,B,x))[1]==(31318+734*x+17948*x**2)%p
 z=(734**2-4*17948*31318)%p
 assert z==51368 and pow(z,(p-1)//2,p)==p-1
 with (root/'slot39.csv').open(encoding='utf-8')as f:L=[[int(s) for s in r]for r in csv.reader(f)]
 assert all(len(r)==43 and r[:4]==sorted(set(r[:4])) for r in L)
 assert len(set(tuple(r[:4])for r in L))==len(L)==39
 assert mat([r[4:] for r in L])==(39,18641)
 print('PASS determinants 18641, 41302, 40472, and 17948*x^2+734*x+31318 (non-square discriminant)')
def families():
 full={(r['k'],r['m']):r for r in read('rows129.json')}
 short={(r['k'],r['m']):r for r in read('rows64.json')}
 target={(4,6):1,(5,14):1,(5,15):1,(6,25):2,(6,26):1,(7,37):1,(7,38):2,(7,39):4,
  (8,54):7,(8,55):6,(8,56):2,(9,72):8,(9,73):13,(9,74):12,(10,93):15,(10,94):25,(10,95):28}
 assert {h:len(d['num'])for h,d in full.items()}==target
 assert {h:d for h,d in full.items() if h[0]<10}=={h:d for h,d in short.items()if h[0]<10}
 assert [(h,len(d['num']))for h,d in short.items()if h[0]==10]==[((10,95),3)]
 for fam,count in [(full,129),(short,64)]:
  assert sum(len(v['num']) for v in fam.values())==count
  for (k,m),v in fam.items():
   g=v['G'];assert len({tuple(b)for b in g})==len(g)
   assert all(len(b)==k and b==sorted(set(b))and min(b)>=0 and sum(b)==m for b in g)
   assert len(v['num'])==len(v['den'])and all(a>0 and a%p for a in v['den'])
   assert all(len(u)==len(g)for u in v['num']) and mat(v['num'])[0]==len(v['num'])
 assert full[10,95]['G']==short[10,95]['G']
 assert mat(full[10,95]['num']+short[10,95]['num'])[0]==28
 for f in [56,59]:
  family={(r['k'],r['m']):r for r in read(f'rows{f}.json')}
  keep={h:v for h,v in short.items() if h!=(9,72)}
  if f==59:
   a=short[9,72]
   keep[9,72]=a.copy()
   for b in ['num','den']:keep[9,72][b]=[a[b][i-1]for i in [3,7,8]]
  assert family==keep and sum(len(r['num'])for r in family.values())==f
 a=next(r for r in read('active.json')if(r['k'],r['m'],r['F'])==(9,72,16))
 assert (a['C'],a['D'],a['rows'])==(4,1,[3,7,8])
 print('PASS row counts 129, 64, 59 and 56, including rows 3,7,8 at F=16')
def poly_gcd(a,b):
 def norm(a):
  a=[v%p for v in a]
  while a and a[-1]==0:a.pop()
  return a
 a,b=norm(a),norm(b)
 while b:
  inv=pow(b[-1],-1,p)
  while len(a)>=len(b):
   n=len(a)-len(b);v=a[-1]*inv%p
   for i,t in enumerate(b):a[i+n]-=v*t
   a=norm(a)
  a,b=b,a
 return [t*pow(a[-1],-1,p)%p for t in a]
def recovery():
 s=read('restore_minors.json')
 for label,r,nrow,ncol,g in [('nine_by_nine',9,25,12,[1]),('eight_by_eight',8,11,8,[0,0,0,p-9,1])]:
  D=s[label];assert len(D)==2
  for m in D:
   for k,h in [('rows',nrow),('columns',ncol)]:
    assert len(m[k])==len(set(m[k]))==r and all(0<=i<h for i in m[k])
   u=m['coefficients'];assert len(u)<=2*r+1 and u[-1] and all(0<=i<p for i in u)
  assert poly_gcd(*[m['coefficients']for m in D])==g
 for m in (4,5,6,20,53):
  D=4*m-4
  assert 9*D-72==12*(3*m-9)
  assert 9*D-78==12*(3*m-9)-6
  def upper(k,v):return v+(k*D-2*v)//(3*m-k)
  assert all(upper(k,v)<=u for k,v,u in ((8,28,38),(7,19,28),(6,11,19),(5,7,13),(8,29,39),(6,14,21),(5,8,14)))
 assert [72+21*r+comb(r,2)+b for r,b in [(1,0),(2,0),(3,0),(3,2),(4,4)]]==[93,115,138,140,166]
 assert 70+131-128-(55-12)==30
 print('PASS four recovery minors, gcd 1 and x^3*(x-9), contact thresholds and n=5 dimension')
def check_nested():
 with gzip.open(root/'old_rows.json.gz','rt',encoding='ascii')as f:table=json.load(f)
 assert len(table)==42 and sum(len(r['rows']) for r in table)==9432
 idx={}
 multi=0
 for r in table:
  k,m,t=r['k'],r['m'],r['pole']
  G=r['pivots']
  b0=G+[b for b,x,v in r['rows']]
  assert len(b0)==len(set(map(tuple,b0)))
  assert all(len(b)==k and b==sorted(set(b)) and b[0]>=0 and sum(b)==m for b in b0)
  assert sorted(r['rows'],key=lambda row:row[0][-1])==r['rows']
  for b,x,v in r['rows']:
   assert x>0 and x%p and len({i for i,y in v})==len(v)
   assert all(0<=i<len(G) and G[i][-1]>=b[-1] and y for i,y in v)
   multi+=bool(v)
  for F in range(8,60):
   if k*F>=t+m:idx[F,k,m]=sum(b[-1]<=F for b,x,v in r['rows'])
 assert multi==383
 active=read('active.json')
 for F,q in [(3,1),(6,2),(7,3),(9,5),(10,6),(11,8),(12,13),(14,22),(15,28),(16,31),(17,56),(18,61),(19,91),(20,128),(21,129)]:
  D={}
  for r in active:
   if r['F']>F:continue
   key=r['k'],r['m']
   old=D.get(key,[])
   a=r['rows']
   assert old==a[:len(old)] and len(set(a))==len(a)==r['C']-r['D']
   D[key]=a
  assert sum(map(len,D.values()))==q
 print('PASS both nested row families and thresholds')
 return idx
def counts():
 idx=check_nested()
 with (root/'multiplicities.csv').open(encoding='utf-8')as f:
  it=csv.reader(f);next(it)
  tab=[tuple(map(int,v))for v in it]
 assert len(tab)==3882
 W=[[0]*96 for _ in range(11)];W[0][0]=1
 r=0
 for F in range(60):
  for k in range(10,0,-1):
   for t in range(95,F-1,-1):W[k][t]+=W[k-1][t-F]
  extra=[0]*5 if F<19 else {19:[3,83,74,28,19],20:[3,85,280,216,170],21:[3,85,280,524,467]}.get(F,[3,85,280,524,892])
  cols=[]
  for k,t in [(9,72),(10,95)]:
   z=a=0
   for m in range(comb(k,2),min(t,k*F-t)+1):
    row=tab[r];r+=1
    q=W[k][m]-W[k][m-1]
    assert row[:6]==(F,k,t,m,k*F-2*m,q)
    h,b,e=row[6:]
    assert 0<=e<=b<=q and b+h==q and e==idx.get((F,k,m),0)
    assert e==(b if k==9 else (extra[m-91] if m>=91 else 0))
    z+=b;a+=h
   assert z+a==W[k][t]
   cols.append(z)
  if F==23:assert (W[10][90],W[10][95],*cols)==(16257,23601,5558,23356)
  if F>=44:assert cols[0]+sum(extra)==9432
  if F==59:assert sum(cols)==70142
 assert r==len(tab)
 print('PASS 3882 spin blocks, F=23 ranks 5558+23356, common-kernel count 7342')
def charged():
 w=sum((a-b)**12*(c-d)**12*(a-c)*(b-d)for a,b,c,d in product([0,1],repeat=4))
 assert w==-2 and w**3*factorial(6)**2==-4147200
 for h,A in [(0,[2,7,13,20,29,39,50]),(1,[0,5,11,19,28,38,50]),(2,[0,5,11,19,28,38,50])]:
  for n in [4,5]:
   z=[(3*n-k)*(s+1-r)-k*(4*n-4+h)+2*r for k,(r,s) in enumerate(zip(A,A[1:]),4)]
   assert z==([2*n-4,n-1,2,2*n-2,n+2,6]if h==0 else
     [2*n-8-4*h,n-5-5*h,3*n-8-6*h,2*n-4-7*h,n-8*h,3*n-5-9*h])
 print('PASS descent arithmetic and explicit twelve-electron graph evaluation')
def main():
 minors();families();counts();charged();recovery()
 print('PASS arithmetic only. Use rebuild.py for the source-level verification.')
if __name__=='__main__':main()
