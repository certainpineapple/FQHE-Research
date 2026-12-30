"""From-scratch rank checks for the nine-body kernel. Use python -B, without -O."""
from gate_three import *
from overlap import cross

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    L=tower()
    for k,start,dims in [(10,44,[0,0,3,9,29,54,112]),(11,57,[0,3,10,33,67,157]),
            (12,70,[0,1,10,22,66,133]),(13,84,[0,0,4,13,40,90]),
            (14,101,[0,5,13,44]),(15,118,[0,2,12])]:
        assert [L[k,start+i].dim for i in range(len(dims))]==dims
    top9()
    init(L)
    nodes(L)
    assert ward15()
    G=inspector(L)
    cross(L,G)
    lead3(L,G)
    no_double()
    say('the nine-body kernel checks OK',round(perf_counter()-clock,2),'seconds')
