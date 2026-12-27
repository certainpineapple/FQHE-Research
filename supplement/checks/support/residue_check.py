"""Boundary cases and two small exact matrices for residue_groups.md."""
from itertools import combinations
from math import comb
from joint_check import basis,oriented,rank
from readout import row,det_mod,P
if not __debug__:raise SystemExit("Python assertions required.")

def small():
    tail=[
       [(10,13,15),(11,12,15),(11,13,14)],
       [(10,13,16),(10,14,15),(11,12,16),(11,13,15),(12,13,14)]]
    xs=[[(0,1,2,5,8)+w for w in parts] for parts in tail]
    xs[1]+=[(0,1,2,5,9)+w for w in [(10,12,16),(10,13,15),(11,12,15),(11,13,14)]]
    xs[1]+=[(0,1,2,6)+w for w in [(7,11,13,15),(7,12,13,14),(8,10,13,15)]]
    for i,g in enumerate(((1,3,4),(1,2,5))):
        t=54+i
        assert 56+sum(comb(x,2)-j*x for j,x in enumerate(g))==t
        X=xs[i]
        assert all(len(x)==8 and sum(x)==t and sorted(set(x))==list(x) for x in X)
        ops=basis(8,t)
        ix=ops.index(tuple(sorted(oriented(g))))
        assert ix==[2,8][i] and len(ops)==len(X)==[3,12][i]
        labels=sorted(set(e for w in ops for e in w))
        cols=[tuple(labels.index(e)for e in w) for w in ops]
        M=[row(x,cols,labels,True)for x in X]
        det=det_mod(M)
        assert det==[41824,54544][i] and rank(M)==len(X)
        print(g,'t',t,'order',len(M),'det mod',P,det,'target (0-based)',ix)
        print('Test labels:',X)

def triples(k):
    for a in range(k+1):
        for b in range(k-a+1):
            yield a,b,k-a-b

def saturation():
    misses=[]
    for g in [(0,3,5),(1,2,5),(0,4,4),(1,3,4)]:
        n=[16+x for x in g]
        for k in [2,4]:
            for a in triples(k):
                p=min(y for y,x in zip(n,a)if x)
                d=sum((y-p)*x for y,x in zip(n,a))
                if 11*k<(p-1)*(k//2)+d:
                    misses.append((g,a))
    assert misses==[((0,3,5),(1,0,3))]
    assert 45>=20+16 and 48-1>=15*(1//2)
    print('Exception to the direct minimum-power test:',misses)
    assert all(11*k-5>=20*(k//2) for k in range(1,2001) if k not in (2,4))
    assert all(11*k-3>=16*(k//2) for k in range(1,2001))
    print('Augmented power inequalities checked for k through 2000.')
def sizes():
    tests=0
    for h in range(1,121):
        for t in range((3*h+1)//2+4,(3*h+1)//2+9):
            for h0,h1,h2 in triples(h):
                u,v,w=t-2-h0,t-h1,t+2-h2
                r=min(u,v)
                assert r>=1 and r<=v<=3*r and 0<=w<=3*r
                tests+=1
        t=max(3,h-2)
        u,v,w=t-2,t,t+2-h
        assert (u,v,w)==((1,3,5-h)if h<=5 else (h-4,h-2,0))
    print('Uniform occupancy tests:',tests)
    for k in range(1,500):
        m=2*k+3
        assert (3*m-1-8)//6==k
        assert 7*m-2*k-3>=5*(k-1)
        assert 7*m-2*k-2>=15*(k//3+1)
    print('Single-hole lower bound and two-slot hypotheses checked for k < 500.')
if __name__=='__main__':
    small();saturation();sizes()
