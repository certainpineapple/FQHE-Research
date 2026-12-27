"""Independent rerun of the primitive lower bounds via small magnetic caps.
Data labels and exact arithmetic taken from the 04_local calculation (reduced.py).
This file only needs rank increments, not full null-space dimensions."""
from reduced import *

GAPS={4:{6:1},5:{14:1,15:1},6:{25:2,26:1},7:{37:1,38:2,39:4},
      8:{54:7,55:6,56:2},9:{72:8,73:13,74:12},10:{93:15,94:25,95:28}}
CAP={4:3,5:7,6:10,7:12,8:15,9:18,10:21}

def verify(upto):
    data={};tic=now()
    for n in range(4,upto+1):
        for t,count in GAPS[n].items():
            v=samples[n,t]
            assert (v['k'],v['m'])==(n,t)
            G,Q,d=row_record(n,t,v)
            assert len(Q)==count
            data[n,t]=(G,Q,d)
            F=min(t-S[n-1],CAP[n])
            B=basis(n,t,F)
            assert B and all(tuple(sorted(set(b)))==b and sum(b)==t and b[-1]<=F for b in B)
            free,X=exact_hw(B)
            # Only need independent TRANSLATION-NULL columns in the ambient space.
            check(B,equations(B),X)
            Z=X[free]
            assert len(free)>0 and Z[0,0] and np.array_equal(Z,Z[0,0]*np.eye(len(free),dtype=object))
            R=exact_eq(n,t,F,B,X,data)
            T=exact_eq(n,t,F,B,X,data,True)
            h=qrank(R)
            h2=rk(np.vstack((R,T)))
            assert h2<=h+count
            if h2!=h+count:h2=qrank(np.vstack((R,T)))
            assert h2==h+count
            print('n',n,'t',t,'F',F,'basis',len(B),'columns',len(free),
                  'lower rank',h,'with new',h2,'increment',count,'seconds',round(now()-tic,2),flush=True)
    print('verified through',upto,flush=True)

if __name__=="__main__":
    verify(int(sys.argv[1]) if len(sys.argv)>1 else 9)
