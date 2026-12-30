from res_space import *
class Registry:
    def __init__(self,mx=9):
        self.mx=mx
        self.data={}
        self.need={}
        self.start={}
        self.act={}
    def get(self,k,j,e,g):
        if k+3*j==10 and e==3 and self.mx==10:return self.data[k,j,e,g]
        if k+3*j<=self.mx:
            if e<0:return empty
            self.need[k+3*j]=max(e,self.need.get(k+3*j,-1))
            return leaf(k,j,e,g)
        if e<self.start[k,j,g]:return empty
        if e<=self.act.get((k,j,False),-100):return leaf(k,j,e,g)
        return self.data[k,j,e,g]
    def group(self,k,j,g,a,b,start,widths,num=50):
        self.start[k,j,g]=start
        self.act[k,j,g]=start-1
        assert k*(a+start-1)+j*(b+start-1)<2*(deg(k)+start-1)
        for e,(wx,wy) in enumerate(widths,start):
            p=Parent(k,j,e,g,a+e,b+e,wx,wy,self.get,num)
            if p.dim==hinv(k,j,e,g) and self.act[k,j,g]+1==e:
                self.act[k,j,g]=e
                p=leaf(k,j,e,g) if p.dim else empty
            self.data[k,j,e,g]=p
    def base7(self):
        self.group(7,1,True,6,-3,0,[(1,0),(2,0),(3,0),(3,2)])
        self.group(8,1,True,7,-4,0,[(1,0),(2,0),(2,0),(3,0)])
        self.group(9,1,True,7,-5,2,[(1,0),(2,0)])
    def base4(self,g=False):
        self.group(4,2,g,3,0,-2,[(1,0),(1,2),(2,2),(3,2),(3,3),(4,3)])
        self.group(5,2,g,4,0,-1,[(1,1),(2,1),(3,2),(4,2)])
        if not g:self.group(6,2,g,5,0,-1,[(2,1),(2,1),(2,3)])
if __name__=='__main__':
    r=Registry()
    r.base7()
    r.base4()
    say('done',r.need,r.act)
