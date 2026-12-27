"""Select three m=95 rows after explicitly separating the last-orbital-20 and cap-19 subspaces."""
from selection import *
thresholds=[0,0,1,5,10,18,29,42,57,75,95]
def pure10(F,exact=False):
 B=basis(10,95,F,thresholds)
 if exact:
  J,X=exact_hw(B)
  assert len(J)==X.shape[1]
 else:
  J,X=hmod(B,equations(B),P); X=X.astype(np.int64)
 assert X.shape[1]=={19:2,20:5}[F]
 print('ten free electrons',F,'support',len(B),'primary',X.shape[1],flush=True)
 return B,X
def build64():
 data=load_rows()
 out={k:v for k,v in data.items() if k[0]<10}
 G,Q,d=data[10,95];L=modular(Q,d)
 T=[]
 for cap in [19,20]:
  B,X=pure10(cap,True)
  Z=subrows(B,X,G);T.append(Z)
  assert rk(mm(L,(Z%P).astype(np.int64)))==X.shape[1]
 B,Y=integer_inputs(94,20,25,data,371094)
 H,C,e=data[10,94]
 assert rk(mm(modular(C,e),(subrows(B,Y,H)%P).astype(np.int64)))==25
 A=op_lookup(B,Y,G,94,'w')
 U=T[0]
 plain,M=constrained_block(Q,d,U,6)
 last,V=constrained_block(Q,d,np.column_stack([U,A]),1)
 R=np.vstack([M[4:6],V])
 assert rk(mm(R,mm(L,(T[1]%P).astype(np.int64))))==3
 assert not np.any(mm(R,mm(L,(U%P).astype(np.int64))))
 assert not np.any(mm(V,mm(L,(A%P).astype(np.int64))))
 out[10,95]=(G,np.array(plain[4:6]+last,object),[1]*3)
 assert not np.any(out[10,95][1]@U)
 assert not np.any(out[10,95][1][-1]@A)
 assert rk(out[10,95][1])==3
 save_rows(out,here/'rows64.json')
 print('PASS: 64 rows, including three exact ten-body directions at m=95')
if __name__=='__main__':build64()
