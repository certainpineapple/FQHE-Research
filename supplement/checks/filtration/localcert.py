"""Fixed integer certificates for the L=n-6 elimination."""
from leading import *
from lowmoment import Llocal,case,val
from pathlib import Path
import json
def data():
    out={}
    d=[]
    for l,t in ((3,-1),(4,1),(6,6)):
        assert cuts(l,t,d,3)
    out['annihilated']=d
    out['two']=[]
    for r,q in ((3,1),(4,0),(5,-1)):
        H,A,R=pairtest(r,q)
        M=matrix(np.array([[v.get(a,0) for a in A] for v in R.values()],object))
        lines=nullrows(M)
        if q<0:assert not len(lines)
        else:
            v=[next((z for I,u,h,z in gen(q,0,7,20) if u==20 and I==i and h==15),0)*sg(i+a) for i,a in zip(H,A)]
            assert len(lines)==1 and any(v) and (M*fmpz_mat([[y] for y in v])).is_zero()
        out['two'].append([r,q,len(H),M.rank(),lines.tolist()])
    out['three']=[]
    for w in range(-1,5):
        H,M,U=lowest(6,w,3 if w>=3 else 4)
        assert len(H)==M.rank()+U.rank()
        out['three'].append([w,len(H),M.rank(),U.rank()])
    print('low j',flush=True)
    out['one']=[]
    r=8
    A=tuple(range(2*r+3))
    for j in range(2,6):
        M,R=case([(tuple(range(2*(10-j)+3)),j)],3)
        assert M.rank()==1
        print('full j',j,'r',1,flush=True)
    for u in range(r+5,0,-1):
        X=[(tuple(a for a in A if a!=h),u-dec(h)[0]) for h in A if 2<=u-dec(h)[0]<=val(h)]
        M,R=case(X,3 if u>=4 else 4)
        print('d',u,'dim',len(X),'rank',M.rank(),'rows',len(R),flush=True)
        assert M.rank()==len(X)-int(u==1)
        out['one'].append([u,len(X),M.rank()])
    return out
if __name__=='__main__':Path('cert/local.json').write_text(json.dumps(data(),indent=1),encoding='utf8')
