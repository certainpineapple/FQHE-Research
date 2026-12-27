"""Independent small integer ranks for a single triple contraction."""
from derivative_jet import *
def check(n,t):
    G=[a for a in v.configurations(n,t,t) if all(sum(a[:i])>=v.low(i) for i in range(1,n))]
    X=v.exact(n,G,v.ops(n,t))
    D=defaultdict(lambda:np.zeros(X.shape[1],dtype=object))
    for g,w in zip(G,X):
        for i,j,k in combinations(range(n),3):
            a,b,c=g[i],g[j],g[k]
            u=g[:i]+g[i+1:j]+g[j+1:k]+g[k+1:]
            D[u]+=w*((c-a)*(c-b)*(b-a)*(-1)**(i+j+k))
    r=(rank(X),rank(np.array(list(D.values()))))
    print(n,t,X.shape,'rank, rank E1',r,flush=True)
    return r
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    for (n,t),r in [((6,26),(1,1)),((7,39),(3,3)),((7,40),(12,11))]:
        assert check(n,t)==r
    print('PASS')
