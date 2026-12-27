"""Higher elimination with the proven nine-electron relations."""
from lift import *
K9=[0]*35+[1,8,17,40,65,60,23,-25,-85,-131,-165,-169,-143,-74,41,161,251,
   297,286,207,92,-47,-180,-280,-311,-280,-183,-65,53,147,204,210,165,92,
   10,-57,-95,-89,-75,-54,-21,14,35,44,28,4,-13,-12]

def get9():
    k=9
    assert TABLE[9]==K9
    got=defaultdict(list)
    D={};init=Initial(k,[0])
    h=hilb(K9,k,42)
    for d in range(43):
        if not h[d]:
            D[d]=np.empty((0,dim(k,d)),np.int64)
            continue
        A=np.load(here/f'ideal-9-{d}.npy')
        assert len(A)==h[d]
        R=shift_span(k,d,D)
        b=Basis(dim(k,d),len(A))
        b.add(R)
        old=b.used
        b.add(A)
        b.check()
        D[d]=b.rows.astype(np.int64)
        got[d].extend(D[d][old:])
        init.add_mons(0,[mons(k,d)[j] for j in b.lead])
        info('gen',k,d,len(A),'fresh',len(A)-old)
    assert add([1],init.num(),-1)==K9
    return got

def run10(dm=58):
    k=10
    limit=0
    if '--resume' in sys.argv:
        mod=Module(k,{},K9,dm)
        for d in range(35,dm+1):
            f=here/f'saved-relations-{d}.npy'
            if not f.exists():break
            for a in np.load(f):mod.push(d,int(np.flatnonzero(a)[-1]),a.copy())
            mod.pairs.pop(d,[])
            limit=d+1
        assert limit>=52
        info('resumed',limit,mod.U.count(),mod.L.count())
    else:
        z=get9()
        mod=Module(k,z,K9,dm)
    for d in range(limit,dm+1):
        R=mod.calc(d)
        if d>=35 and '--checkpoint' in sys.argv:
            q=np.array([v for block in mod.monomials for m,r,v in block if r==d],np.uint16)
            np.save(here/f'saved-relations-{d}.npy',q)
        if len(R):
            if (here/f'trial-{k}-{d}.npy').exists() and '--compare' in sys.argv:
                assert np.array_equal(R,np.load(here/f'trial-{k}-{d}.npy'))
            np.save(here/f'trial-{k}-{d}.npy',R.astype(np.uint16))
            v=add(add(mod.U.num(),mod.L.num()),multiply(add([1],K9,-1),[1]*k),-1)
            info('k',k,d,'U',mod.U.count(),'L',mod.L.count(),'last',len(v)-1,'first',next((i for i,vv in enumerate(v) if vv),None))
            if v==[0]:
                assert (d,mod.U.count(),mod.L.count())==(55,436,3793)
                print('U complete',k,d,mod.U.count(),mod.L.count(),flush=True)
                print('U numerator',mod.U.num(),flush=True)
                return
    raise RuntimeError('need larger dm')
if __name__=='__main__':
    if not __debug__:raise RuntimeError("without -O")
    run10()
