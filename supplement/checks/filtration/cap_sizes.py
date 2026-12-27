"""Exact cutoff ranks on the exceptional sizes. Uses real CF layers and includes the ordinary states."""
from small import *
import json
from time import monotonic
def lowdim(n,L):
    return int(1<=L<=n)+int(L<=n and (n-L)%2==0)+int(L<=n-2 and (n-L)%2==0)
def calc(n,L,cut,kmax=6,save=1,store=0):
    t=monotonic()
    s=Spin(n,L,low=0,highmax=cut)
    old=Path('cert',f'small_{n}_{L}.json')
    x0=json.loads(old.read_text()) if old.exists() else {}
    loc=x0.get('ordered_probes',[])
    r=x0.get('dim_Z1',spin0(n,L))
    if not loc:
        rng=random.Random(5011+n*17+L)
        for j in range(r+2):
            y=rng.sample(list(range(1,n+9)),n+1)
            loc.append((y[:n-1],y[n-1:]))
    print('n,L,cut,cols',n,L,cut,s.size,'target',r,flush=True)
    A=[]
    for k in range(3,kmax+1):
        Y=sector(s,k,True);clear()
        A.append(Y)
        print('k',k,'rows',len(Y),'time',round(monotonic()-t,2),flush=True)
    T=np.vstack(A)
    assert not T[:,np.array(s.joints)<2].any()
    print('computing probes',flush=True)
    P=np.array([prim(directZ(s,w,x)) for w,x in loc],object)
    print('probe time',round(monotonic()-t,2),flush=True)
    if store:
        np.savez_compressed(Path('scratch',f'cs_{n}_{L}_{cut}_{kmax}.npz'),T=T,P=P)
    def sample(ind):
        B=T[:,ind];A=P[:,ind];z=int(ind.sum())
        lr=matrix(B).rank()
        return [z,lr,matrix(np.vstack((B,A))).rank()-lr]
    V={}
    for j in range(1,cut+1):
        if j>1 and j not in s.joints:continue
        V[j]=sample(np.array(s.joints)<=j)
        print(' cap',j,V[j],round(monotonic()-t,2),flush=True)
        if V[j][-1]>=r:break
    assert V[1][-1]==lowdim(n,L)
    rec={'n':n,'L':L,'cut':cut,'kmax':kmax,'target':r,'ranks_Q':V,'probes':loc}
    if save:
        Path('cert',f'caps_{n}_{L}_{cut}_{kmax}.json').write_text(json.dumps(rec,indent=1),encoding='utf8')
    return rec
def standard():
    for n,L,cut in [(4,0,4),(4,2,6),(5,1,6),(6,2,5),(6,0,5),(7,1,5),(7,3,4),(8,0,5),(8,2,3),(8,4,3),(9,3,4),(9,5,4),(10,4,5),(11,5,7)]:
        r=calc(n,L,cut,store=1)
if __name__=='__main__':
    if len(sys.argv)>1:calc(*map(int,sys.argv[1:]))
    else:standard()
