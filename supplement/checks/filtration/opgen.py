"""Recover exact bivariate polynomial coefficients of the two local
solutions. Independently check the resulting formulas later."""
from usymbol import *
import json
def mono(i,j):return (1,i,j,i*i,i*j,j*j)
def learn(t):
    IJ=[(u+5,v+8) for u in range(3) for v in range(3-u)]
    W=matrix(np.array([mono(i,j) for i,j in IJ],object))
    C=[];L=None
    for i,j in IJ:
        X,B=field(t,i,j)
        assert all((2*a).denominator==1 for V in B for a in V)
        C.append([int(2*v) for V in B for v in V])
        labels=[(b,I,y-j,dec(h)[0]-i,dec(h)[1]) for b in range(2) for I,y,h in X]
        if L is None:L=labels
        assert L==labels
    G=W.solve(fmpz_mat(C)).transpose().tolist()
    A=[]
    for (b,I,u,p,y),V in zip(L,G):
        if any(V):
            assert all(v.denominator==1 for v in V)
            A.append([b,list(I),u,p,y,list(map(int,V))])
    return A
@cache
def coefficients(t):
    return json.loads(Path('cert/ops.json').read_text(encoding='utf8'))[t]
def gen(t,b,i,j):
    # scaled by 2. b=0,1 denotes the arbitrary C_i or D_i hole.
    for B,I,u,p,y,V in coefficients(t):
        if b!=B:continue
        w=sum(a*v for a,v in zip(mono(i,j),V))
        if w:yield tuple(I),j+u,row(i+p,y),w
def gen_ext(t,b,i,j):
    R=defaultdict(int)
    for I,u,h,w in gen(t,b,i,j):
        if h in I:continue
        H=(*I,h)
        R[tuple(sorted(H)),u]+=sg(H)*w
    return tidy(R)
if __name__=='__main__':
    X=[learn(t) for t in range(2)]
    Path('cert/ops.json').write_text(json.dumps(X,indent=None),encoding='utf8')
    for t,T in enumerate(X):
        print('t',t,'count',len(T))
        for v in T:
            if v[0]==0:print(v)
        for i,j in [(10,22),(6,16),(9,9)]:
            U,B=field(t,i,j)
            for b,E in enumerate(B):
                assert {(I,y,h):v for I,y,h,v in gen(t,b,i,j)}=={k:2*v for k,v in zip(U,E) if v}
