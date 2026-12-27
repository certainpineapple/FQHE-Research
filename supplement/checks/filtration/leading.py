from opgen import *
def lexlead(H):
    return sum(dec(h)[0] for h in H[:2])
def lowest(r,w,kmax=3,display=False):
    # All three remaining holes are small, restrict to r-1 or lower.
    J=tuple(range(2*r+3))
    H=[g for g in combinations(range(2*(r-1)+3),3) if sft(g)==w and lexlead(g)<=1]
    H=[g for g in H if dec(g[-1])[0]+lexlead(g)<=4]
    if not H:return {}
    R=defaultdict(dict)
    for G in H:
        S=tuple(s for s in J if s not in G)
        for k in range(3,kmax+1):
            for y,v in Olocal(k,S).items():R[k,y][G]=v*sg((*G,*S))
    Y=matrix(np.array([[r0.get(h,0) for h in H] for r0 in R.values()],object).reshape(-1,len(H)))
    K=nullrows(Y)
    A=[]
    for a in [0,1]:
        i=w-a
        for b in (0,1):
            if i+b<0:continue
            Z=gen_ext(a,b,i,16)
            V={G:v for (G,j),v in Z.items() if j==16 and v}
            if not V:continue
            assert all(G in H for G in V),(w,V,H)
            A.append([V.get(g,0) for g in H])
    U=matrix(np.array(A,object).reshape(-1,len(H)))
    assert (Y*U.transpose()).is_zero()
    print('w',w,'basis',len(H),'rows',len(R),'rank',Y.rank(),'kernel',len(K),'gen',U.rank(),flush=True)
    if display:print(H,K.tolist())
    return H,Y,U
if __name__=='__main__':
    for w in range(-1,5):lowest(6,w,3)
