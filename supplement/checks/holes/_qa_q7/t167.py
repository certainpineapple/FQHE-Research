exec(open('../../outputs/Jain37_many/lall.py').read().split('for t in range(163')[0])
t=167
L=np.load('../proof18/left141.npz')
I=L['B'][:,-1]<25
S0=np.array((1<<L['B'][I]).sum(1)+(1<<25),np.int32)
X=L['X'][I].astype(np.int32)
a=masks(t-1);b=masks(t)
T0=np.r_[a,-b];Y=np.zeros((len(T0),X.shape[1]),np.int32)
print(len(X),X.shape,len(a),flush=True)
D.lift(t,len(X),S0,X,len(Y),T0,Y,X.shape[1])
K=kn(Y[:len(a)])
print('after',K.shape,flush=True)
if K.shape[1]:
 B=np.array([[i for i in range(26) if u>>i&1] for u in b.tolist()])
 Y=mm(Y[len(a):],K)*26%P
 I=(B.cumsum(1)<np.array(S[1:]+[t])).any(1)
 J=kn(Y[I]);print(t,K.shape,J.shape,flush=True)
 np.savez('F167',B=B,X=mm(Y,J),K=mm(K,J))
