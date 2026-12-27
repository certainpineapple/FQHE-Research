"""Recover small electron selectors for the 09 upper bounds.
Use with the 01 reference directory that has a built exact10 shared library.
The standalone joint_check.py validates the saved matrices without that build.
"""
from pathlib import Path
from hashlib import sha256
import sys,json,csv
import numpy as np
from flint import nmod_mat
from joint_check import basis,check_tables,P
if not __debug__:raise SystemExit('Python assertions required.')
ROOT=Path(__file__).resolve().parent
ref=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else ROOT/'review01'/'reference'
sys.path.insert(0,str(ref))
import verify10

def main():
    out=[]
    for n,t in [(8,56),(10,95)]:
        ops=basis(n,t)
        if n==8:
            doc=json.loads((ref/'local'/'disk_8_56.json').read_text('utf-8'))
            assert [tuple(map(tuple,c)) for c in doc['operator_lists']]==ops
            K=doc['right_kernel_as_rows']
            with (ref/'local'/'disk_8_56.csv').open() as f:
                rd=csv.reader(f)
                next(rd)
                all_rows=[list(map(int,row)) for row in rd]
            G=[r[:8] for r in all_rows]
            Y=[r[8:] for r in all_rows]
        else:
            assert ops==verify10.operators()
            with (ref/'d1095_null.csv').open() as f:K=[list(map(int,w)) for w in csv.reader(f)]
            with (ref/'test_rows.csv').open() as f:G=[list(map(int,w)) for w in csv.reader(f)]
            a=np.array(G,np.int32)
            print('Rebuilding ten-electron coefficient rows',len(G),flush=True)
            Y=verify10.columns(a).tolist()
        M=nmod_mat(Y,P)
        W,r=M.transpose().rref()
        piv=[next(j for j in range(W.ncols()) if int(W[i,j])) for i in range(r)]
        A=[Y[j] for j in piv];X=[G[j] for j in piv]
        if n==8:
            # Same deterministic 128-bit convolution for an 8-particle input.
            raw=np.empty((r,len(ops),4),np.uint32)
            verify10.lib.coefficients(n,r,len(ops),np.array(X,np.int32),np.array(ops,np.int32),raw)
            val=raw[:,:,3].view(np.int32).astype(object)
            for j in (2,1,0):val=val*(1<<32)+raw[:,:,j].astype(object)
            assert val.tolist()==A
        out.append(dict(n=n,t=t,rows=X,values=A,kernel=K))
    check_tables(out)
    p=ROOT/'joint_tables.json'
    b=json.dumps(out,separators=(',',':')).encode('ascii')+b'\n'
    if p.exists():
        assert b==p.read_bytes()
        print('Saved coefficient tables reproduced byte for byte.')
    else:p.write_bytes(b)
    print('Bytes and SHA-256:',len(b),sha256(b).hexdigest())
if __name__=='__main__':main()

