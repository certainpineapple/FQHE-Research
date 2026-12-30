"""Audit the direction of JK14 (sufficiency) dimension estimates and the hidden kernel.
Imports the original probe and residue generators. Reconstruct the data of
[x^8] and spectator equations by separate elimination and binomial recursion.
A distinct reproducible grid is used for the unmerged upper bounds."""
from pathlib import Path
import os,sys,math
for name in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS']:
    os.environ[name]='1'
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'kernel'))
import res_space as rs, ward_full as w, numpy as np, flint
from functools import cache
from random import Random
from contextlib import redirect_stdout
from io import StringIO
flint.ctx.threads=1
p=w.P
assert __debug__
def rank(A):
    return int(flint.nmod_mat((A%p).tolist(),p).rank()) if A.size else 0
def solve(A,B):
    # Solve A X=B via a square independent row restriction and check the rest.
    R,d=flint.nmod_mat((A.T%p).tolist(),p).rref()
    assert d==A.shape[1]
    ii=[next(i for i,x in enumerate(row) if x) for row in R.tolist()[:d]]
    Y=w.arr(flint.nmod_mat((A[ii]%p).tolist(),p).inv())@B[ii]%p
    assert not ((A@Y-B)%p).any()
    return Y
def grid(k,j,i):
    return tuple(Random(378101+107*i).sample(range(1,p),k+j))
rs.points=grid
def hidden(U):
    # D_9[5] in ordinary probe coordinates, decomposed as sum of
    # mean^h times the invariant columns of D_9[5-h], 0<=h<=5.
    V=w.fusedrow(9,5,0)
    cols=[]
    for h in range(6):
        M=w.leaf(9,0,5-h,False).maps[0]
        print('TI9 excess',5-h,'dimension',M.shape[1])
        cols.append(w.powerMean(9,5-h,h)@M%p)
    A=np.hstack(cols)
    AC=A@U.C%p
    assert rank(V@A%p)==A.shape[1]==224
    # Embed every actual invariant D_10[2] column in the 29 candidate coordinates.
    T=w.leaf(10,0,2,False).maps[0]
    H=w.op(10,2,8)@T%p
    embed=solve(V@AC%p,V@H%p)
    assert rank(embed)==27
    B=w.fusedrow(10,2,2)@T%p
    W=embed@w.ker(B)%p
    assert rank(B)==23 and rank(W)==4
    print('TI10 actual 27 inside 29. E2 rank',rank(B),'embedded invisible dimension',rank(W))
    # Project the full [x^8] polynomial. Mean powers remain independent.
    image=w.fusedrow(9,5,2)@AC%p
    basic=[w.covector()@AC%p,w.fusedrow(9,5,3)@AC%p]
    assert rank(basic[0]@embed%p)==0
    for a,b,size in [(5,2,24),(4,0,22)]:
        rows=basic[:]
        # Free cap 12 excludes the coefficient of x^13, obtained from
        # (sum d_i)^5 [x^8]. Center cap is on the whole [x^8] polynomial.
        if a==4:
            Z=AC
            for e in range(5,0,-1):Z=w.op(9,e,'D')@Z%p
            rows.append(w.fusedrow(9,0,2)@Z%p)
        if b==0:
            with redirect_stdout(StringIO()):
                Q=w.cap(9,5,2,3,28)
            rows.append((np.array(Q,dtype=object)%p).astype('int64')@AC%p)
        D=np.vstack(rows)
        assert rank(D)==29-size
        assert rank(np.vstack([image,D])@W%p)==0
        assert rank(np.vstack([image,D]))==25
        assert rank(image@w.ker(D)%p)==size-4
        print('mixed caps',a,b,'candidate',size,'visible',size-4,'combined nullity 4 matches embedded actual kernel')
@cache
def alt(F,seq,q=0):
    # Return coefficients in D_9[5] of mean(F)^q F at the specified powers.
    # Expand just one external mean per step, unlike simultaneous multinomial read().
    if isinstance(F,w.Leaf):
        # If equality with the explicit minors is known, multiply by
        # the full mean first and only then take each specified coefficient.
        Y=w.powerMean(F.l,F.e,q)@F.maps[0]%p
        l=F.l; t=F.t+q
        for a in seq:
            Y=w.op(l,t-w.deg(l),a)@Y%p
            t-=a; l-=1
        assert l==9 and t==40
        return Y
    out=np.zeros((len(w.inputs(9,5)),F.dim),dtype='int64')
    for j in range(min(q,seq[0])+1):
        ini=math.comb(q,j)*pow(F.l-1,q-j,p)*pow(F.l,-q,p)%p
        a=seq[0]-j
        _,m,_,kids=F.blocks[0]
        h=a-m
        assert h>=0
        pos=0
        for d,G in kids:
            C=F.C[pos:pos+G.dim,:]
            pos+=G.dim
            if h>d: continue
            fac=ini*(-1)**h*math.comb(d,h)*pow(math.comb(m+h,h),-1,p)%p
            z=alt(G,seq[1:],q-j+d-h)
            out=(out+fac*(z@C%p))%p
    return out
def main():
    print('original residue generators, independent grid seed 378101+107i')
    f=w.Full()
    U=w.top9()
    hidden(U)
    # Carry the entire unresolved spaces at 48,49 and 59,60. Use explicit
    # minor coordinates only on degrees already identified by dimension.
    for l,items in [(10,[(44,1,0),(45,2,0),(46,3,3),(47,4,9),(48,6,29),(49,6,54)]),
                    (11,[(57,1,0),(58,4,3),(59,4,10),(60,4,33)]),
                    (12,[(70,1,0),(71,2,1),(72,3,10)])]:
        for d,j,goal in items:
            e=d-w.deg(l)
            if l==10 and d==48: M=U
            else: M=rs.Parent(l,0,e,False,d-w.deg(l-1),0,j,0,f.get,22,goal)
            assert M.dim==goal
            f.D[l,e]=M
            if (l,d) in [(10,46),(10,47),(11,58)]:
                assert w.hinv(l,0,e,False)==M.dim
                f.D[l,e]=w.leaf(l,0,e,False)
    g=w.covector()
    for l,seqs,ans in [(10,[(8,)],28),(11,[(11,8)],9),(12,[(12,12,8),(13,11,8)],8)]:
        F=f.D[l,2 if l==10 else 1]
        test=[]
        for s in seqs:
            Y=alt(F,s)
            assert not ((w.fusedrow(9,5,0)@((Y-w.read(F,s))%p))%p).any()
            test.append(g@Y%p)
        r=rank(np.vstack(test))
        print('rows at',l,seqs,'independent rank',r,'left',F.dim-r)
        assert F.dim-r==ans
    print('PASS projected images and spectator rows')
if __name__=='__main__':main()
