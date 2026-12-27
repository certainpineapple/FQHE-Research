"""Exact upper bound for n>=8 via a subset of the contacts.
K candidate space is constructed from the necessary conditions B.35.
Extra probes are chosen until separation is certified on this space and C.
"""
from small import *
from bridge import Bridge
from itertools import combinations_with_replacement
from math import prod
import json
def upper(n,L,q=65521,kmax=5):
    s=Spin(n,L,low=0)
    t=monotonic()
    T=[]
    for k in range(3,kmax+1):
        T.append(sector(s,k))
        clear()
    T=np.vstack(T)
    rz=matrix(T).rank()
    num_low=sum(l<2 for l in s.joints)
    assert not T[:,:num_low].any()
    print('upper contacts',n,L,'cols',s.size,'low',num_low,'rank T',rz,'time',round(monotonic()-t,1),flush=True)
    v=Spin(n,L,q)
    A=Bridge(v)
    a=spin0(n,L)
    assert a==len(A.level)
    rng=random.Random(84+n*10+L)
    loc=[]; evaluated=[]; data=[]
    for u in range(a+8):
        X=rng.sample(list(range(1,n+10)),n+1)
        w,x=X[:-2],X[-2:]
        D=directZ(s,w,x)
        R=A.data(np.array([X],np.int64))[0]
        # Combine all (B.35) solutions with the ordinary CF probes.
        J=int(prod((z-y)**10 for y,z in combinations(w,2)))
        row=list(map(int,(R[int(A.top):]*(J%q))%q))+list(map(int,D[:num_low]%q))
        if nmod_mat(data+[row],q).rank()>len(data):
            loc.append(X);data.append(row)
            evaluated.append(prim(D))
        if len(data)==a:break
    assert len(data)==a
    P=np.array(evaluated,object)
    y=matrix(np.vstack((T,P))).rank()-rz
    print('upper result',n,L,'max contacts',kmax,'rank',rz,'Z1<=',y,'W',a,'time',round(monotonic()-t,1),flush=True)
    assert y>=a-1
    record={'n':n,'L':L,'kmax':kmax,'input_multiplicities':s.mult,'rank_T_Q':rz,'rank_paired_on_T_kernel_Q':y,
            'dim_A':a,'probes':loc,'check_prime_for_probe_separation':q}
    Path('cert').mkdir(exist_ok=True)
    Path('cert',f'upper_{n}_{L}.json').write_text(json.dumps(record,indent=1),encoding='utf8')
    return y
if __name__=='__main__':
    args=sys.argv[1:]
    if args:upper(*map(int,args))
    else:
        for n,L in [(9,1),(10,0),(10,2)]:upper(n,L)
