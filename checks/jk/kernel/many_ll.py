from gate_three import *
def run():
    TMAX[12]=72
    L=tower(12,Random(171783).sample(range(10,P-10),15))
    init(L)
    gate=inspector(L)
    F=two(L[12,72])
    B=Gate(F,ker(gate(12,72,3)))
    say('12,72,E3zero',B.dim)
    assert B.dim==4
    H=Parent(7,2,0,True,6,-1,1,0,lambda *r:B,4)
    assert H.dim==1
    Z=tuple(range(7,58))
    M=arr(nmod_mat([[pow(a,b,P) for b in range(51)] for a in Z],P).inv())
    def read(i):
        # separated clumps with deviations (1,2,4), center 0; (1,3,5), center i
        return B.value((1,2,4,1+i,3+i,5+i,0,i),1)[0]
    E=M[-1]@np.stack([read(i) for i in Z])%P
    say('LL',E,'q72',E@H.C%P,'time',perf_counter()-clock)
    assert (E@H.C%P).any()
if __name__=="__main__":run()
