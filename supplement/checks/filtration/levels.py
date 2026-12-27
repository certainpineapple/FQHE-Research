"""Direct all-layer highest-weight witnesses for a double-point block at n>=8."""
from penalty import *
from joint import scale,p,conv
from bridge import Pair
from small import spin0
import json
def evaluate(n,L,exact=True,cut=None,q=p):
    t=monotonic()
    sz=Spin(n,L,None if exact else q,highmax=cut)
    s=Spin(n,L,q,highmax=cut)
    if exact:
        for d,(a,idx,C) in sz.blocks.items():
            s.blocks[d]=a,idx,np.array(C%q,dtype=np.int64)
        s.cols={l:np.array(C%q,dtype=np.int64) for l,C in sz.cols.items()}
    rows=[];A=[];ranks=[];sizes=[]
    for k in CHANNELS:
        R=sector(sz,k,True)
        A.append(R)
        rows.append(conv(R,s))
        sizes.append(len(R))
        u=matrix(np.vstack(rows),q).rank()
        ranks.append(int(u))
        print('progress',n,L,k,'rank',u,'t',round(monotonic()-t,1),flush=True)
        clear()
    T=np.vstack(rows)
    r=ranks[-1]
    if exact:
        rz=matrix(np.vstack(A)).rank()
        assert r==rz
    f=Pair(s)
    expected=spin0(n,L)
    P,W=f.data(expected+4,111)
    data=[]
    for l in sorted(s.cols):
        hw=np.array(s.joints)<=l
        R,P0=T[:,hw],P[:,hw]
        lhs=matrix(R,q).rank()
        rhs=matrix(np.vstack([R,P0]),q).rank()
        data.append((int(l),int(hw.sum()),lhs,rhs-lhs))
    print('result n L exact',n,L,exact,'W',expected,'layers (last,n,rT,rjoint-rT)',data,'t',round(monotonic()-t,2),flush=True)
    record={'n':n,'L':L,'rank_T_Q_checked':exact,'size_T':sizes,'ranks':ranks,'q':q,'paired_probes':W.tolist(),'by_cutoff_mod':data}
    Path('cert').mkdir(exist_ok=True)
    Path('cert',f'levels_{n}_{L}_{"exact" if exact else "pilot"}.json').write_text(json.dumps(record,indent=1),encoding='utf8')
    return record
if __name__=='__main__':
    if len(sys.argv)>1:
        args=list(map(int,sys.argv[1:]))
        evaluate(args[0],args[1],True if len(args)<3 else bool(args[2]),args[3] if len(args)>3 else None)
    else:
        for n,L in [(8,0),(8,2),(8,4),(9,1),(9,3),(9,5)]:evaluate(n,L)
