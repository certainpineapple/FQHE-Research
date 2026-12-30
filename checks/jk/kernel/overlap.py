from fifteen import *

def indy(A,n):
    if not A:return ZERO(0,n)
    return projectionbasis(concat(A).T).T
def inspector(L):
    @cache
    def gate(k,t,j):
        N=L[k,t]
        if j==0:return np.eye(N.dim,dtype=np.int64)
        if k==9:
            if not N.dim:return ZERO(0,0)
            W=fusedrow(9,t-35,j)
            if W.size==0:return ZERO(0,N.dim)
            return W@leaf(k,0,t-35,False).maps[0]%P
        Q=[]
        if k>=12:
            for p in range(t-TMAX[k-3],t-lo(k-3)+1):
                try:V=groupRead(L,N,p)
                except ReadRange:continue
                for v,A in V.items():
                    Q.append(gate(k-3,v,j-1)@A%P)
        if k-1>=3*j:
            for a in range(N.m,t-lo(k-1)+1):
                for v,A in pathRead(N,(a,)).items():
                    Q.append(gate(k-1,v,j)@A%P)
        return indy(Q,N.dim)
    return gate
def ytest(L,gate,k,t,b,j):
    N=L[k,t]
    Q=[]
    for p in range(b+1,t-lo(k-3)+1):
        V=groupRead(L,N,p)
        for v,A in V.items():Q.append(gate(k-3,v,j-1)@A%P)
    return indy(Q,N.dim)


def commute(N):
    # Check the same labelled coefficient used to expand a triple
    # before/after another electron. Unavailable orders are not constraints.
    from itertools import combinations_with_replacement
    k=N.k;t=N.t
    Q=[];hits=0;total=0
    for b in combinations_with_replacement(range(t-lo(k-1)+1),k-9):
        if not (t-40<=sum(b)<=t-35):continue
        r=b[::-1]
        if any(sum(r[:i])>t-lo(k-i) for i in range(1,k-9)):continue
        total+=1
        G=None
        # For k=12 this includes overlap of two placements in a triple.
        # For k=13 move a distinguished electron past the entire triple.
        for w in sorted(set(permutations(r))):
            if k==13 and w[1:]!=tuple(sorted(w[1:],reverse=True)) and w[:3]!=tuple(sorted(w[:3],reverse=True)):continue
            try:M=pathRead(N,w)
            except ReadRange:continue
            if G is None:G=M;continue
            hits+=1
            for i in set(G)|set(M):
                Q.append((G.get(i,0)-M.get(i,0))%P)
    C=indy(Q,N.dim)
    say('orders k,t,partitions,equalities,independent',k,t,total,hits,len(C))
    assert hits>0
    return C

def coincidence(L):
    # Strip (Y-Z)^12. Its leading coefficient for an exactly coincident pair
    # is sampled after all but 3 free particles have been read.
    @cache
    def y(k,t):
        N=L[k,t]
        if k==9:
            A=leaf(9,0,t-35,False)
            assert t-11<=30
            B=arr(nmod_mat([[pow(a,d,P) for d in range(31)] for a in range(31)],P).inv())[12]
            W=np.stack([B@np.stack([fastrow(9,t-35,points(3,1,i)[:3]+(0,)*3+(x,)*3) for x in range(31)])%P@A.maps[0]%P for i in range(15)])
            return indy([W],N.dim)
        return indy([y(k-1,v)@A%P for a in range(N.m,t-lo(k-1)+1) for v,A in pathRead(N,(a,)).items()],N.dim)
    return y

def physical15(L):
    for t in (119,120):
        F=L[15,t]
        M=[X for b in range(17,t-101) for X in pathRead(F,(b,)).values()]
        bound=ker(concat(M)).shape[1]
        say('physical Mtotal (quotient),dim,cap16 leaves',t,F.dim,bound)
        assert bound==t-119

def cross(L,gate):
    y=coincidence(L)
    for k,t in [(12,72),(13,86)]:
        R=commute(L[k,t])
        M=concat([gate(k,t,3),R])
        J=ker(M)
        Y=y(k,t)
        assert J.shape[1]==(4 if k==12 else 1)
        say('k,t,E2 probes rank,E3 and order residual,plus coincidence zero',
            k,t,rkM(gate(k,t,2)),J.shape[1],ker(concat([M,Y])).shape[1])
        assert rkM(gate(k,t,2))==L[k,t].dim
        assert ker(concat([M,Y])).shape[1]==(2 if k==12 else 1)
        if k==13:
            for g in (-1,-2):
                V=ytest(L,gate,k,t,40+g,2)
                up=ker(concat([M,V])).shape[1]
                say('13 t86 gamma',g,'residual',up)
                assert up==2+g
    physical15(L)
