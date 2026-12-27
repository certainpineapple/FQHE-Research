from small3 import *
from itertools import permutations
from math import comb
def det_binom(a,p):
    val=0
    for t in permutations(p):
        sg=(-1)**sum(x>y for x,y in combinations(t,2))
        val+=sg*prod(comb(x,y) for x,y in zip(a,t))
    return val%P
def test(t=138):
    with np.load(root/('v%d.npz'%t)) as data:
        B=data['B']
        k={137:1,138:8,139:18,140:55}[t]
        ids=np.flatnonzero((B[:,2]==2)&(B[:,3]==5))
        X=data['X'][ids,:k].copy().astype('int64')
        B=B[ids,4:].copy().tolist()
    print(t,'size',len(B),k,flush=True)
    R=defaultdict(lambda:np.zeros(k,dtype=np.int64))
    for a,v in zip(B,X):
        for w in combinations(range(8),4):
            r=tuple(z for z in range(8) if z not in w)
            u=tuple(a[z] for z in r)
            c=tuple(a[z] for z in w)
            R[u]+=((-1)**sum(w))*det_binom(c,(0,1,2,6))*v
    H=defaultdict(lambda:np.zeros(k,dtype=np.int64))
    for a,v in R.items():
        for b,p,f in triple(a):
            H[(b[0],p)]+=f*(v%P)
    a0=np.array([59728,36937,12479,39922,47107,1993,15147,1],dtype=np.int64)
    Q=np.array([a0]).T
    print('H rows',len(H),'raw rank',len(pivots(np.array(list(H.values()))%P)))
    v1=sorted((u,int((h%P)@a0%P)) for u,h in H.items() if (h%P)@a0%P)
    print('nonzero entries',len(v1),v1[:5],flush=True)
    assert len(H)==602 and len(pivots(np.array(list(H.values()))%P))==8
    assert sum(w*pow(3,u[0],P)*pow(2,u[1],P) for u,w in v1)%P==16429
    print('evaluation',sum(w*pow(3,u[0],P)*pow(2,u[1],P) for u,w in v1)%P,flush=True)
if __name__=='__main__':test()
