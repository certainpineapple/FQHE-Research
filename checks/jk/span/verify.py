"""Exact upper + joint modular lower. All numbers for the proof are recomputed.
Usage: python -B verify.py
"""
import columns as C
from columns import (labels,comb,base,joint,cutrows,cleanup,trip,rank,fmpz_mat,prime)
from collections import defaultdict
assert __debug__
def cases():
    # (i free, j triples, normalized degree d, another triple zero, single and pair caps)
    for i,lo,hi in [(6,11,11),(6,13,13),(9,35,37),(10,46,48),(11,58,62),(12,76,76)]:
        for d in range(lo,hi+1):yield (i,0,d,True,None,None,None)
    for i,hi in [(6,11),(7,18),(8,27),(9,37),(10,49)]:
        for d in range(base(i),hi+1):yield (i,1,d,True,None,None,None)
    for i,j,d,a,g,b in [(7,2,20,6,-1,None),(8,1,28,8,None,15),(9,1,38,9,None,None),
            (8,2,28,8,-1,None),(8,1,29,8,0,15),(8,2,29,8,-1,None),
            (9,1,39,10,0,18),(10,1,50,11,None,21),(6,2,14,6,-1,11)]:
        yield (i,j,d,True,a,g,b)
    for i,j,hi in [(5,2,6),(6,2,13),(7,2,19),(8,2,27),
            (3,3,-1),(4,3,4),(5,3,8),(6,3,14),(7,3,19),(8,3,28),
            (2,4,-2),(3,4,1),(4,4,3),(5,4,8),(6,4,13),
            (3,5,0),(4,5,3)]:
        for d in range(base(i),hi+1):yield (i,j,d,False,None,-1,None)
def mode(ty,exact):
    joint.cache_clear();trip.cache_clear();cleanup()
    C.types=ty;C.exact=exact
def key(i,j,d):
    return (i+3*j,d-base(i),j)
def lower():
    mode(C.families,False)
    out={}
    print('i j d more alpha gamma pair | formal lower')
    for i,j,d,more,a,g,b in cases():
        k,e,_=z=key(i,j,d)
        n=3*len(labels(k,e))
        # Only probe rows of necessary conditions, never use the modular rank as an upper bound.
        V=joint(k,e,j+1).tolist() if more else []
        V+=cutrows(k,e,j,a,g,b,True)
        r=rank(fmpz_mat(V))
        print(i,j,d,int(more),*('-' if x is None else x for x in (a,g,b)),'|',n,r,flush=True)
        assert z not in out
        out[z]=r
    return out
def upper(lo):
    # A fused image is bounded by the unfused dimension. For a few cases
    # of small residual i we instead certify the fused dimension directly.
    todo={z:r for z,r in lo.items() if r<3*len(labels(z[0],z[1]))}
    mode(C.families,True)
    for z in list(todo):
        k,e,j=z
        if k==6 or k-3*j<=2:
            r=joint(k,e,j).nrows()
            print("joint upper",*z,r,flush=True)
            assert r==todo.pop(z)
    bounds=defaultdict(list)
    for typ in C.families:
        mode((typ,),True)
        for k,e,j in sorted(todo):
            use=j if k-3*j<=6 and j>=2 else 0
            r=joint(k,e,use).nrows()
            bounds[k,e,j].append(r)
            print("side",*typ,"upper",k,e,j,"via",use,r,flush=True)
    print("k e j | side upper bounds, joint lower")
    for z,r in sorted(todo.items()):
        print(*z,"|",*bounds[z],r,flush=True)
        assert sum(bounds[z])==r
    mode(C.families,True)
def table():
    E={k:0 for k in range(4,20)}
    for i,j,d,*_ in cases():E[i+3*j]=max(E[i+3*j],d-base(i))
    for k in [6,9,10,11,12]:E[k]=max(1,E[k])
    for k,e in E.items():print("cutoff",k,base(k),e,base(k)+e+comb(k,2))
if __name__=="__main__":
    table()
    R=lower();upper(R)
    print("PASS",len(R),"tests at",prime,"with integer upper checks")
