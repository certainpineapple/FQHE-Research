"""Compare raw and normalized evaluations, all 82 columns at common points."""
from e4 import allwords,minimum,evaluate,P
import triple_direct as dr
from itertools import product
from math import comb,prod

def check():
    dr.p=P
    W=sorted(tuple(sorted(w)) for c,w in allwords(12,minimum(12)+3))
    assert W==list(dr.words(12,3)) and len(W)==82
    x=1,5,13
    H=[1]
    for u in x*5:H=[a-u*b for a,b in zip(H+[0],[0]+H)]
    ct=0
    for j,k in [(-2,-1),(-2,1),(-1,0),(0,1),(-1,4),(1,2)]:
        for w in W:
            c=0
            for a in range(j+4):
                for b in range(k+a+4):
                    for t in range(j-a+4):
                        z=j-a-t,k+a-b
                        if sum(z)<-3:continue
                        c+=(-1)**a*comb(21,a)*H[b]*H[t]*evaluate(w,x,tuple(sorted(z)))
            raw=dr.value(w,x,j,k)
            assert (raw*prod(x)**2+c)%P==0,(w,j,k,raw,c%P)
            ct+=1
    print('compared',ct,'raw entries at p',P)
if __name__=='__main__':check()
