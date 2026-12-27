"""Check order-two analytical result by irreducible multiplicities.
With n<9 the bound of the proof need not hold. Also give exact group ranks
at all cached low spins for the smaller systems."""
from cap_sizes import *
from lowmoment import tn,hval,sft
from itertools import combinations
def local():
    data={}
    for k in (3,4):
        shift=hval(k)-2*(k-1)+2
        for T in combinations(range(6),k-1):
            r=shift-sft(T)
            if r in (0,1):
                for u in range(r+1):
                    lam=(1,)*(r-u)
                    val=tn(k,2,u,T,lam)
                    data[str((k,T,u,lam))]=val
                    print(k,T,u,lam,val)
    Path('cert/occ_local.json').write_text(json.dumps(data,indent=1),encoding='utf8')
def group(s,l):
    c=[]
    for a in s.cols[l]:
        hh={sum(s.orbs[i][0]==0 for i in s.H[j]) for j in np.flatnonzero(a)}
        assert len(hh)==1
        c.append(next(iter(hh)))
    return c
def compare(n,L,cut,kmax=6):
    A=np.load(Path('scratch',f'cs_{n}_{L}_{cut}_{kmax}.npz'),allow_pickle=True)
    s=Spin(n,L,low=0,highmax=cut)
    gg=[]
    for l in s.cols:gg+=group(s,l)
    h=np.array(gg)
    T=A['T']
    P=A['P']
    lo=np.array(s.joints)<2
    a=matrix(P[:,lo]).rank()
    def g(flags):
        D=(np.array(s.joints)==2)&np.isin(h,flags)
        if not D.any():return [0,0,0]
        T0=T[:,D]
        r=matrix(T0).rank()
        U=nullrows(matrix(T0))
        Z=P[:,D]@U.T
        j=matrix(np.hstack((Z,P[:,lo]))).rank()-a
        return [int(D.sum()),len(U),j]
    return [g([i]) for i in range(4)]+[g([0,1]),g([0,1,2,3])]
def mult(v,d,z,L):
    # V_v x wedge^2 V_d or V_v x V_d x V_z
    if z<0:W=range(2*d-2,-1,-4)
    else:W=range(abs(d-z),d+z+1,2)
    return sum(abs(w-v)<=2*L<=w+v and not (v+w)%2 for w in W)
def run():
    local()
    tab=[]
    for f in Path('scratch').glob('cs*_6.npz'):
        n,L,c,k=map(int,f.stem.split('_')[1:])
        B=compare(n,L,c,k)
        T=[mult(4,n,-1,L),mult(3,n-1,n,L),mult(2,n-1,-1,L),0]
        U=[int(2<=L<=n-2),int(1<=L<=n-2),0,0]
        print(n,L,'group2 raw,ker,extra',B,'formal',T,U,flush=True)
        tab.append(dict(n=n,L=L,cut=c,obs=B,pred=[T,U]))
        if n>=9:
            assert [x[1] for x in B[:4]]==T and [x[-1] for x in B[:4]]==U
            assert B[-1][1]==sum(T) and B[-1][2]==sum(U)-int(L==n-2)
    Path('cert/occ_samples.json').write_text(json.dumps(tab,indent=1),encoding='utf8')
if __name__=='__main__':run()
