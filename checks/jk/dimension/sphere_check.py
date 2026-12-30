"""Independent small checks. Direct integer pair products, orbital projection
and all 3^9 electron derivative choices. Run after verify.py. Python 3 + NumPy.
"""
from itertools import combinations, permutations, product
from math import prod
from fractions import Fraction as Q
import numpy as np
from verify import P, evaluate, configs, degrees, as_matrix


def moments3(z, a, b):
    """Truncated exp(log G), computed over Q by ordinary polynomial products."""
    zero=(0,0,0)
    log={}
    def add(c, *idx):
        u=tuple(idx.count(i) for i in range(3))
        log[u]=log.get(u,0)+c
    for i,j in combinations(range(3),2):
        d=Q(1,z[i]-z[j])
        add(d,i)
        add(-d,j)
        add(-a*d**2/2,i,i)
        add(-a*d**2/2,j,j)
        add(b*d**2,i,j)
        add(-a*b*d**3,i,i,j)
        add(a*b*d**3,i,j,j)
        add(-3*a*a*b*d**4/2,i,i,j,j)
    term=out={zero:Q(1)}
    out=out.copy()
    for k in range(1,7):
        new={}
        for p,v in term.items():
            for t,c in log.items():
                q=tuple(i+j for i,j in zip(p,t))
                if max(q)<=2:
                    new[q]=new.get(q,0)+c*v/k
        term=new
        for q,v in term.items():
            out[q]=out.get(q,0)+v
    def alternating(rows):
        total=0
        for p in permutations(range(3)):
            s=(-1)**sum(i>j for i,j in combinations(p,2))
            q=tuple(rows[i][0] for i in p)
            total+=s*out[q]*(2**q.count(2))*prod(x**rows[j][1] for x,j in zip(z,p))
        return total
    return alternating([(2,0),(1,0),(2,1)]),alternating([(0,0),(1,1),(2,2)])


def test_three():
    # Degrees at most (2,2) in C and (1,1) in T. Exact interpolation grid.
    for a,b in product(map(Q,range(3)),repeat=2):
        u=2*a*a*b+a*a+4*a*b-4*a-2*b*b-4*b+3
        c,_=moments3((0,1,3),a,b)
        assert c==35*u/54
        for z,row in zip(configs(3),[(162,72,-216),(Q(686,27),Q(196,27),Q(-608,27)),
                                      (Q(81,2),Q(51,2),-69)]):
            _,t=moments3(z,a,b)
            assert t==row[0]+row[1]*(a+2*b)+row[2]*a*b
    print("Exact three-electron checks over Q passed.")


def shifted(f,i):
    # Multiplication by x_i, with x_i^3=0. Digit i has place value 3^i.
    g=np.zeros_like(f)
    g.reshape(-1,3,3**i)[:,1:,:]=f.reshape(-1,3,3**i)[:,:2,:]
    return g


def direct_pair_product(z,s,r):
    f=np.zeros(3**9,dtype=np.int64)
    f[0]=1
    for i,j in combinations(range(9),2):
        d=pow(z[i]-z[j],-1,P)
        for _ in range(s):
            f=(f+d*(shifted(f,i)-shifted(f,j)))%P
        for _ in range(r):
            f=(f+d*shifted(f,i))%P
            f=(f-d*shifted(f,j))%P
    return f


def batch_det(t):
    # All square matrices over F_P. Singular pivots give zero determinants.
    m,k,_=t.shape
    out=np.ones(m,dtype=np.int64)
    ids=np.arange(m)
    inv=np.array([0]+[pow(x,-1,P) for x in range(1,P)],dtype=np.int64)
    for j in range(k):
        p=j+np.argmax(t[:,j:,j]!=0,axis=1)
        t[ids,j,:],t[ids,p,:]=t[ids,p,:].copy(),t[ids,j,:].copy()
        d=t[:,j,j]
        out=out*d*np.where(p==j,1,-1)%P
        f=t[:,j+1:,j]*inv[d,None]%P
        t[:,j+1:,j+1:]=(t[:,j+1:,j+1:]-f[:,:,None]*t[:,None,j,j+1:])%P
    return out


def projected_weights(z,tau):
    n=3
    L=8*tau+n-1
    orbitals=sorted((j-l,l) for j,l in product(range(n),range(3)))
    # Untouched y-monomial degree beta. Include derivatives on y^j.
    def weight(beta,h,l):
        x=beta+h
        return prod(x+i for i in range(1,l+1))*prod(L-2-x+i for i in range(1,3-l))
    q=np.arange(3**9)[:,None]//(3**np.arange(9))%3
    mats=np.zeros((len(q),9,9),dtype=np.int64)
    for j,(h,l) in enumerate(orbitals):
        u,v,w=[weight(t,h,l) for t in range(3)]
        assert (u-2*v+w)%2==0
        cf=[u,v-u,(u-2*v+w)//2]
        for i,x in enumerate(z):
            vals=[]
            for t,c in enumerate(cf):
                assert h+t>=0 or c==0
                vals.append(c*x**(h+t)%P if c else 0)
            mats[:,i,j]=np.array(vals,dtype=np.int64)[q[:,i]]
    return batch_det(mats)*2**(q==2).sum(axis=1)%P


def test_nine():
    z=configs(9)[0]
    line=as_matrix(evaluate([z]),9,1)[0]
    print("raw spherical check at",z)
    for tau in (1,2,4):
        w=projected_weights(z,tau)
        L=8*tau+2
        factor=-pow(tau,13,P)*L*(L+1)**4%P
        for s in range(tau+1):
            r=tau-s
            raw=int(w@direct_pair_product(z,s,r))%P
            a=pow(tau,-1,P)
            b=s*a*a%P
            terms=np.array([pow(a,i,P)*pow(b,j,P)%P for i,j in degrees(9,1)])
            expected=int(line@terms)%P
            assert raw==factor*expected%P
            print(f"s={s}, r={r}, raw={raw}, factor={factor}, canonical={expected}")
    print("All nine-electron checks passed.")


if __name__=="__main__":
    test_three()
    test_nine()
