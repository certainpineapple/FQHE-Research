"""Uniform branch exclusion, positive three-level state p=2.
Uses joint_gate.py, joint_boot.py and the general interpolation backend.
Run python -B joint_uniform.py in this directory, with assertions enabled."""
from joint_gate import *
from joint_boot import one

class Restricted(Both):
    """Projected subgroup tested at a confirmed common window."""
    def __init__(self,k,j,e,gate,Q):
        l=k+3*j
        self.k=k;self.j=j;self.l=l;self.e=e;self.g=gate
        self.t=base(l)+e;self.ex=self.ey=0
        assert j in (1,2) and self.t<={7:20,8:29,9:39,10:50,11:59,12:72,13:86}[l]
        C=joint(l,e,j)
        I=pivots(C)
        assert C.nrows()==len(I)==C.rank()
        d=base(k)+e
        cap=Q[j]
        a=d-cap[k-1]
        g=d-Q[j-1][k]
        B=cutrows(l,e,j,a,g,None,True)
        for i in range(2,k-1):
            # All retained-center partial degrees below cap[i] vanish.
            for u in range(base(i),cap[i]):
                def add(p):
                    if len(p)==k-i+1:
                        M=joint(i+3*j,p[0]-base(i),j)
                        for ix in range(1,len(p)):
                            M=tr(M,i+ix+3*j,p[ix]-base(i+ix),p[ix-1]-base(i+ix-1))
                        B.extend(M.tolist())
                        return
                    s=i+len(p)
                    for v in (range(base(s),d+5) if s<k else (d,)):
                        if v-p[-1]<-4*j or v-p[-1]>a:continue
                        if len(p)>1 and v-p[-1]<p[-1]-p[-2]:continue
                        add(p+[v])
                add([u])
        if gate:B+=joint(l,e,j+1).tolist()
        K=rs.ker(np.asarray(B,dtype=np.int64).reshape(-1,C.ncols())[:,I])
        self.dim=K.shape[1]
        self.T=z(C.ncols(),self.dim)
        self.T[I,:]=K
        out('leaf k,j,d,caps,upper',k,j,d,a,g,self.dim)

class Stage(Tree):
    def __init__(self,q1,q2,o7):
        super().__init__()
        self.Q=((0,0,0,2,4,8,14,o7),(0,)+q1,(0,)+q2)
        out('stage q0,q1,q2',self.Q)
    @cache
    def get(self,k,j,e,g):
        if e<0:return rs.empty
        if (k,j,base(k)+e) in self.data:return self.data[k,j,base(k)+e]
        return Restricted(k,j,e,g,self.Q)
    def mk(self,*args):
        # Branches with identical degrees may have different cap choices.
        self.get.cache_clear()
        return super().mk(*args)

def full(H):
    assert H.dim==0
    out('full rank',H.k,H.j,H.d,H.width)

def run():
    assert __debug__
    T=Tree()
    T.mk(8,1,28,9,0,3,0,'A1',20)
    full(T.mk(9,1,37,9,-1,1,0,'A2',10))
    T.mk(8,1,29,10,0,3,0,'A3',52)
    T.mk(9,1,38,10,-1,2,0,'A4',32)
    full(T.mk(10,1,48,10,-2,1,0,'A5',15))

    T=Stage((-2,-2,-1,2,7,13,20),(-2,-2,-1,2,7,13,20),20)
    full(T.mk(8,1,28,8,-1,2,0,'B1',15))
    T.mk(8,1,29,9,0,2,0,'B2',50)
    full(T.mk(9,1,38,9,-1,1,0,'B3',24))
    # As the top coefficient of a decaying center the other center still decays.
    T.mk(8,1,29,9,-1,2,0,'B4',50)
    T.mk(5,2,8,6,1,3,2,'B5',36)
    T.mk(6,2,13,6,0,2,1,'B6',34)
    T.mk(7,2,20,7,0,1,2,'B7',90)
    full(T.mk(8,2,28,8,-1,1,1,'B8',25))

    T=Stage((-2,-2,0,4,8,14,21),(-2,-2,0,3,8,13,20),21)
    T.mk(5,2,8,5,0,2,1,'C1',42)
    full(T.mk(6,2,13,5,-1,1,1,'C2',20))

    T=Stage((-2,-2,0,4,8,14,21),(-2,-2,0,4,8,14,20),21)
    T.mk(5,2,8,4,0,1,1,'D1',40)
    T.mk(5,2,9,5,1,2,1,'D2',45)
    T.mk(6,2,14,6,0,2,0,'D3',50)
    full(T.mk(7,2,20,6,-1,1,0,'D4',28))
    one(7,21,[(4,4),(3,1)])

    T=Stage((-2,-1,1,4,9,15,22),(-2,-1,1,4,8,14,21),21)
    T.mk(5,2,8,4,-1,1,0,'E1',45)
    T.mk(5,2,9,5,0,2,1,'E2',38)
    full(T.mk(6,2,14,6,-1,2,0,'E3',50))
    out('all uniform tests passed')
if __name__=='__main__':run()
