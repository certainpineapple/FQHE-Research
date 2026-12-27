"""Compare spin.cpp with determinants of the single-particle exponential."""
from math import comb
from itertools import combinations
from flint import fmpz_mat
import numpy as np
import base14 as b
P=65521
def subsector(F,n,t,count,rng):
    out=set()
    while len(out)<count:
        values=np.argpartition(rng.integers(0,1<<31,size=(2400,F+1)),n,axis=1)[:,:n]
        out.update(tuple(sorted(x)) for x in values[values.sum(axis=1)==t].tolist())
    return sorted(out)[:count]
def bits(rows):return np.array([sum(1<<a for a in row)for row in rows],np.uint32)
def column(F,a,S,d):
    # coefficient [S] e_{F-r} wedge ((-U)^r/r!)[a].
    # exp(t U) sends z^j to z^j(1+t*z)^(F-j) in one variable.
    value=0
    for j,z in enumerate(S):
        r=F-z
        if r<0 or r>d: continue
        w=S[:j]+S[j+1:]
        M=fmpz_mat([[comb(F-i,l-i) if l>=i else 0 for l in w]for i in a])
        value+=(-1)**(r+j)*int(M.det())
    return value%P
def run():
    rng=np.random.default_rng(29041)
    for F,n,t,d in [(13,6,33,12),(27,13,164,23),(27,13,165,21),(27,13,165,22)]:
        A=subsector(F,n,t,6,rng)
        S=subsector(F,n+1,t+F,39,rng)
        X=np.eye(len(A),dtype=np.uint16)
        Y=np.zeros((len(S),len(A)),np.int32)
        b.lib.spin(F,n,t,d,len(A),bits(A),X,len(A),len(S),bits(S),Y)
        Z=np.array([[column(F,a,w,d)for a in A]for w in S])
        assert np.array_equal(Y%P,Z) and Z.any()
        print('Exact spin determinants',F,n,t,d,Z.size,'entries, nonzero',np.count_nonzero(Z),flush=True)
    print('Spin coefficient checks passed.')
if __name__=='__main__':run()
