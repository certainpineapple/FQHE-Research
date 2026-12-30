"""Necessary projected subgroup equations for both families together.
Uses only 26's general residue interpolation, never a one-family rank."""
from ward_joint import *
from functools import lru_cache
from random import Random
import res_space as rs
assert __debug__ and rs.P==prime
def grid(k,j,i):
    from itertools import combinations
    if i<len(grids(k,j)):return grids(k,j)[i]
    return tuple(Random(3389*i+7993).sample(range(1,prime),k+j))
@cache
def grids(k,j):
    from itertools import combinations
    V=Random(9978).sample(range(1,prime),k+5+j)
    return [tuple(V[q] for q in R)+tuple(V[k+5:]) for R in sorted(combinations(range(k+5),k),key=max)]
rs.points=grid
@cache
def plan(l,e):
    t=base(l)+e
    A=joint_coeff(l,t)
    TT=terms(l,t,t-base(l-1))
    ids=[i for i,s in enumerate(TT) if s[2]==0]
    T=[TT[i][3:] for i in ids]
    # After an affine normalization the first triple is at zero.
    # The other l-3 variables can be repeated, so evaluate distinct powers.
    todo=[]
    while T and T[0]:
        D={}
        take=[]; power=[]
        for i,s in enumerate(T):
            for h,b in enumerate(s):
                if h and b==s[h-1]:continue
                v=s[:h]+s[h+1:]
                power.append(b); take.append(D.setdefault(v,len(D)))
        todo.append(tuple(np.array(a,dtype=np.int64) for a in (take,power,np.cumsum([0]+[len(set(s)) for s in T])[:-1])))
        T=list(D)
    return A[ids],todo
@cache
def binom_table(D,r):
    return np.array([[(-1)**j*rs.binomial(-i,j) for i in range(D+1)] for j in range(r)],dtype=np.int64)
@lru_cache(maxsize=32000)
def evaluate(l,e,U,r):
    A,ops=plan(l,e)
    D=base(l)+e-base(l-1)
    H=z(r,1);H[0][0]=1
    coeff=binom_table(D,r)
    for p,(take,power,idx) in zip(U[::-1],ops[::-1]):
        L=np.array([pow(p,i,prime) for i in range(D+r+1)],dtype=np.int64)
        M=coeff[:,power]*L[power[None,:]+np.arange(r)[:,None]]%prime
        G=H[:,take]
        H=np.stack([np.add.reduceat((G[:i+1]*M[i::-1]).sum(axis=0),idx)%prime for i in range(r)])
    return H@A%prime
class Both(rs.Node):
    def __init__(self,k,j,e,gate,gamma=None):
        l=k+3*j
        self.k=k;self.j=j;self.l=l;self.e=e;self.g=gate
        self.t=base(l)+e;self.ex=self.ey=0
        assert j>0 and self.t<={7:20,8:29,9:39,10:50,11:59,12:72,13:86}[l]
        C=joint(l,e,j)
        I=pivots(C)
        assert C.nrows()==len(I)==C.rank()
        B=cutrows(l,e,j,None,gamma,None,True)
        if gate:B+=joint(l,e,j+1).tolist()
        K=rs.ker(np.asarray(B,dtype=np.int64).reshape(-1,C.ncols())[:,I])
        self.dim=K.shape[1]
        self.T=z(C.ncols(),self.dim)
        self.T[I,:]=K
        out('leaf',k,j,base(k)+e,self.dim)
    @lru_cache(maxsize=30000)
    def canon(self,Z,r):
        return self.jets(Z,r)
    def value(self,Z,r):
        return super().value(Z[self.k:]+Z[:self.k],r)
    def jets(self,S,r):
        assert S[0]==0
        U=tuple(sorted(S[self.j:]+S[1:self.j]*3))
        return evaluate(self.l,self.e,U,r)@self.T%prime
@cache
def leaf(k,j,e,gate):
    if e<0:return rs.empty
    return Both(k,j,e,gate)
class Tree:
    def __init__(self,gate=True):
        self.gate=gate
        self.data={}
    def get(self,k,j,e,g):
        if (k,j,base(k)+e) in self.data:return self.data[k,j,base(k)+e]
        return leaf(k,j,e,g)
    def mk(self,k,j,d,a,b,x,y,name='',n=20,goal=0):
        out('begin',k,j,d,name)
        H=rs.Parent(k,j,d-base(k),self.gate,a,b,x,y,self.get,n,goal,name)
        self.data[k,j,d]=H
        return H
def test():
    T=Tree()
    def cert(*args):
        H=T.mk(*args)
        assert H.dim==0
    T.mk(5,2,8,6,2,3,3,'S',36)
    T.mk(6,2,13,7,1,3,2,'G',29)
    cert(7,2,19,7,-1,2,0,'Idec',25)
    T.mk(7,2,19,7,0,2,1,'I',12,1)
    cert(8,2,26,7,-2,1,0,'26',2)
    T.mk(8,1,28,9,0,3,0,'B',12,2)
    cert(8,2,27,8,-1,1,1,'27',6)
    cert(4,3,3,4,-1,2,1,'Ddec',30)
    T.mk(4,3,3,4,1,2,3,'D',28,14)
    cert(5,3,7,5,-1,2,1,'Vdec',35)
    T.mk(5,3,6,4,0,1,2,'U',10,1)
    T.mk(5,3,7,5,1,2,2,'V',18,7)
    cert(6,3,12,6,-1,2,0,'Wdec',16)
    T.mk(6,3,12,6,0,2,1,'W',16,2)
    cert(7,3,18,6,-1,1,0,'Z',6)
    for j in (4,5):
        T.mk(1,j,-2,-2,0,0,1,'A',3)
        T.mk(2,j,-2,0,0,1,1,'B',12)
        T.mk(2,j,-1,1,1,1,2,'C',25)
        T.mk(3,j,-1,1,0,1,1,'E',12)
        T.mk(3,j,0,2,1,2,2,'F',16)
        cert(4,j,3,3,-1,1,0,'Ddec',25)
    T.mk(4,4,3,4,1,2,2,'D4',38)
    cert(5,4,7,4,-1,1,0,'V4',20)
    # The sole restricted child. Both preceding center deletions
    # take the top coefficient (width one); decay is inherited.
    T.data[7,1,21]=Both(7,1,3,True,-1)
    T.mk(7,2,20,8,-1,2,1,'Jdec',58)
    cert(7,3,19,7,-1,1,1,'Pdec',47)
    out('all joint gate certificates passed')
if __name__=='__main__':test()
