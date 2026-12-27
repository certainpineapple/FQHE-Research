"""A small rank used only for the simple-root computation."""
from packet_jets import prove,p
from nine import rank
from math import isqrt
if __name__=='__main__':
    assert __debug__ and not any(p.P%d==0 for d in range(2,isqrt(p.P)+1))
    _,w,b=prove(9,2,verbose=True)
    assert len(w)==len(b)==27
    r,d=rank([[p.coefficient(x,v)for y,v in w]for x in b])
    assert (r,d)==(27,55098)
    print('p',p.P,'rank',r,'det mod p',d)

