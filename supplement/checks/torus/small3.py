from local9_certificate import *
from functools import lru_cache
from itertools import product
root=Path(__file__).resolve().parent/'rank'
@lru_cache(None)
def sel(q):
    out=[]
    for w in combinations(range(q),3):
        v=tuple(i for i in range(q) if i not in w)
        out.append((w,v,(-1)**sum(w)))
    return out
def triple(a):
    for w,v,s in sel(len(a)):
        i,j,k=w
        x,y,z=a[i],a[j],a[k]
        yield tuple(a[l] for l in v),x+y+z-3,(y-x)*(z-y)*(z-x)*s

def build(t):
    with np.load(root/('v%d.npz'%t)) as data:
        B=data['B']
        k={137:1,138:8,139:18,140:55}[t]
        a=B[:,2]==2
        X=data['X'][a,:k].astype('int64')
        B=B[a,3:].tolist()
    print('size',t,len(B),k,flush=True)
    G=defaultdict(lambda:np.zeros(k,dtype=np.int64))
    for a,v in zip(B,X):
        if sum(a[-3:])<65:continue
        for b,p,f in triple(a):
            if p<62:continue
            G[(b,p)]+=v*f
    H=defaultdict(lambda:np.zeros(k,dtype=np.int64))
    for (b,p),v in G.items():
        v=v%P
        for c,q,f in triple(b):
            H[(c,p)]+=v*f
    A=defaultdict(lambda:np.zeros(k,dtype=np.int64))
    B=defaultdict(lambda:np.zeros(k,dtype=np.int64))
    C=defaultdict(lambda:np.zeros(k,dtype=np.int64))
    D=defaultdict(lambda:np.zeros(k,dtype=np.int64))
    for (b,p),v in H.items():
        v=v%P
        if p>63:A[(b,p)]+=v
        if p==62:B[b]+=v
        if p==63:
            C[b]+=v
            B[b]+=21*v
            for i in range(3):
                if i==2 or b[i]+1<b[i+1]:
                    c=b[:i]+(b[i]+1,)+b[i+1:]
                    B[c]+=7*v
            i,j,l=b
            D[sum(b)]+=v*((j-i)*(l-i)*(l-j))
    def cut(K,J,what):
        if not J or not K.shape[1]:print(what,K.shape,flush=True);return K
        Z=(np.array(list(J.values()))%P)@K%P
        K=K@null(Z)%P
        print(what,K.shape,flush=True)
        return K
    Z=np.eye(k,dtype=np.int64)
    K=cut(Z,A,'bounded')
    Q=cut(K,B,'noRes')
    T=cut(Q,D,'noRes+maxT')
    L=cut(T,C,'noRes+maxT+dec')
    assert tuple(w.shape[1] for w in (K,Q,T,L))=={137:(1,0,0,0),138:(7,1,0,0),139:(10,0,0,0),140:(29,10,10,0)}[t]
    print('all',Q.tolist() if Q.shape[1]<3 and Q.shape[1]>0 else None,flush=True)
if __name__=='__main__':
    for t in range(137,141):build(t)
