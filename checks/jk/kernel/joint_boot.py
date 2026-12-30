"""Joint, three-particle zero-value sector. Conditional tests for 12 free electrons.
Run after joint_gate.py, no cached inputs are read."""
from joint_gate import *
def one(k,d,requirements):
    l=k+3
    e=d-base(k)
    C=joint(l,e,1)
    gate=fmpz_mat(joint(l,e,2).tolist()+cutrows(l,e,1,None,None,None,True))
    def paths(s,v,i,u):
        if s==i+1:return [(w,v) for w in range(base(i),u)]
        return [p+(v,) for w in range(base(s-1),min(u+16,v+4)+1)
                for p in paths(s-1,w,i,u) if v-w>=w-p[-2]]
    r=gate.rank()
    assert C.nrows()==C.rank()
    for i,u in requirements:
        for p in paths(k,d,i,u):
            a=joint(i+3,p[0]-base(i),1)
            for ix in range(1,len(p)):
                a=tr(a,i+ix+3,p[ix]-base(i+ix),p[ix-1]-base(i+ix-1))
            gate=stack(gate,a)
            if rank(gate)==C.nrows():
                assert gate.rank()==C.nrows()
                out('one',k,d,'cut',requirements,'rank',r,'to',C.nrows())
                return
    raise AssertionError((k,d,requirements))
class Mixed(Both):
    def __init__(self,k,j,e,gate):
        l=k+3*j
        self.k=k;self.j=j;self.l=l;self.e=e;self.g=gate
        self.t=base(l)+e;self.ex=self.ey=0
        assert j>0 and self.t<={7:20,8:29,9:39,10:50,11:59,12:72,13:86}[l]
        C=joint(l,e,j)
        I=pivots(C)
        assert C.nrows()==len(I)==C.rank()
        d=base(k)+e
        cap={1:-2,2:-1,3:1,4:4,5:8}
        a=d-cap[k-1] if k>1 else None
        g=d-cap[k] if j>1 else None
        B=cutrows(l,e,j,a,g,None,True)
        # Project constraints on smaller fixed groups retaining all centers
        for i in range(2,k-1):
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
        out('leaf',k,j,base(k)+e,self.dim)

@cache
def restricted(k,j,e,gate):
    if e<0:return rs.empty
    return Mixed(k,j,e,gate)
class Tower(Tree):
    def get(self,k,j,e,g):
        key=(k,j,base(k)+e)
        return self.data[key] if key in self.data else restricted(k,j,e,g)
def test():
    for k,d in [(5,6),(6,12),(7,19),(7,20)]:
        one(k,d,[(4,3)])
    for k,d in [(5,7),(6,13),(7,21)]:
        one(k,d,[(4,4),(3,1)])
    T=Tower()
    for j in (2,3):
        if j==3:
            T.mk(2,j,0,2,1,2,2,'2x',28)
            T.mk(3,j,1,2,0,1,1,'3',35)
            T.mk(3,j,2,3,1,2,1,'3x',37)
            T.mk(4,j,4,3,0,1,1,'4',36)
            T.mk(4,j,5,4,1,2,1,'4x',30)
        A=T.mk(5,j,8,4,0,1,1,'5',40)
        if j==3:assert A.dim==0
        if j==2:
            assert T.mk(6,j,13,5,-1,1,0,'6',30).dim==0
        T.mk(5,j,9,5,1,2,1,'5x',35)
        B=T.mk(6,j,14,6,0,2,0,'6x',35)
        if j==3:assert B.dim==0
        C=T.mk(7,j,21,7,-1 if j==2 else 0,1,int(j>2),'7',40)
        if j==3:assert C.dim==0
        if j==2:
            assert T.mk(8,j,29,8,-1,1,0,'8',30).dim==0
    j=4
    T.mk(1,j,-2,-2,0,0,1,'1',6)
    T.mk(2,j,-1,1,0,1,1,'2',12)
    T.mk(3,j,1,2,0,1,1,'3',35)
    T.mk(4,j,4,3,0,1,1,'4',36)
    assert T.mk(5,j,8,4,0,1,1,'5',40).dim==0
    out('all conditional joint tests passed')
if __name__=='__main__':test()
