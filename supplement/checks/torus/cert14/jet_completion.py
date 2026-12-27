"""Certificate for note 68. From the distribution root run
    python cert14/jet_completion.py
after compiling rank/exact.cpp. No saved basis at any of the 8 tested degrees.
The optional flag --reuse-disks skips only the independent reconstruction
of the 6 existing disk tables already checked by rank/disk_verify.py.
"""
import json,os,sys
from pathlib import Path
os.environ["OPENBLAS_NUM_THREADS"]="1"
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/"rank"))
import numpy as np
import verify as v, blocks as b, cert15 as c, verify_all as va
if not __debug__:raise RuntimeError("assertions are required")
P=v.P
input_disks=[(6,26),(7,39),(8,54),(8,55),(8,56),(9,74)]
# k,t, number of Slater labels, derivative kernel, upper, raw rank, previous rank
cases=[(4,8,2,1,1,1,0),(5,16,8,2,2,2,0),(5,17,11,2,2,4,2),
       (6,27,37,6,6,7,1),(6,28,49,5,5,12,7),(7,41,204,17,16,28,12),
       (8,57,950,45,38,78,40),(9,75,4110,126,92,168,76)]
def main():
    sel=json.loads((here/"jet_rows.json").read_text("ascii"))
    ranks={}
    for k,t in input_disks:
        G,Y=c.data(k,t)
        ops=v.ops(k,t)
        assert ops==va.labels(k,t-b.S[k])
        if "--reuse-disks" not in sys.argv:
            A=np.loadtxt(v.here/"local"/f"disk_{k}_{t}.csv",delimiter=",",
                         skiprows=1,dtype=np.int64)
            assert np.array_equal(G,A[:,:k])
            assert np.array_equal(v.exact(k,G,ops),A[:,k:])
        ranks[k,t]=Y.shape[1]
        print("disk",k,t,len(G),len(ops),ranks[k,t],flush=True)
    for k,t,n,d,u,r,h in cases:
        # The forward prefix suffices here, verified by listing it independently.
        cap=t-b.S[k-1]
        G=[a for a in v.configurations(k,t,t)
           if all(sum(a[:i])>=b.S[i] for i in range(1,k))]
        assert G==b.labels(k,cap,t,b.S[:k]+[t]) and len(G)==n
        checks=[(j,l) for j,l in input_disks if j<k]
        ti,W=b.solve(G,cap,checks)
        assert ti==d and W.shape==(n,u) and len(v.piv(W))==u
        ids=sel[f"{k}_{t}"]
        assert len(set(ids))==len(ids)==r and all(0<=i<n for i in ids)
        ops=va.labels(k,t-b.S[k])
        A=v.exact(k,[G[i] for i in ids],ops)
        R=len(v.piv((A%P).astype("int64")))
        if t==b.S[k]:prev=0
        elif (k,t)==(7,41):prev=len(va.labels(7,1)) # upper bound alone suffices
        else:prev=ranks[k,t-1]
        assert R==r and prev==h and R-prev==u
        # Rank <= upper on the TI kernel plus previous upper by differentiation.
        ranks[k,t]=R
        print("jet",k,t,"rows",n,"TI",ti,"upper",u,"lower",R,"-",prev,"=",u,flush=True)
    print("JET COMPLETION PASS",flush=True)
if __name__=="__main__":main()

