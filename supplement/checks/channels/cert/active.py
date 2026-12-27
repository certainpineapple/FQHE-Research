"""Choose independent row indices at finite flux in the 129-row hierarchy.
The exact dimension bounds are proved by local.py. The modular nonzero minors here
select nested sets that attain them; no floating-point tolerance is involved.
"""
from local import *
def build():
 rows=load_rows()
 out=[]
 for k,m in sorted(rows):
  G,Q,d=rows[k,m]
  active=[];free=set(range(len(Q)))
  for F in range((2*m+k-1)//k,1+min(stable[k],m-S[k-1])):
   B,X=geth(k,m,F,gets())
   W=mm(modular(Q,d),subrows(B,X,G))
   order=active+sorted(free)
   J=[order[i]for i in rrows(W[order])]
   c,h,r=quant(k,m,F,rows)
   # Equal dimensions ensure every modular primary lifts over Z_(P).
   assert c==X.shape[1] and r==len(J) and J[:len(active)]==active
   active=J
   free-=set(J)
   print(k,m,F,c,h,r,[i+1 for i in J],flush=True)
   out.append(dict(k=k,m=m,F=F,C=c,D=h,rows=[i+1 for i in J]))
   if not free:break
  assert not free
 path=here/'active.json'
 obj=json.dumps(out,separators=(',',':'))+'\n'
 if path.exists():assert path.read_text('ascii')==obj
 else:path.write_text(obj,encoding='ascii')
 print('PASS: nested minimal subsets of rows129.json for every flux')
if __name__=='__main__':build()
