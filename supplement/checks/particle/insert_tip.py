"""Independence of a further CF copy by a 3 by 3 subdeterminant."""
from insert import columns,phi
from verify_small import coefficient
from itertools import combinations
def det3(X):
    a,b,c=X
    return a[0]*(b[1]*c[2]-b[2]*c[1])+a[1]*(b[2]*c[0]-b[0]*c[2])+a[2]*(b[0]*c[1]-b[1]*c[0])
if __name__=='__main__':
    X,Y=[c for (g,r),c in columns(phi()) if g==9]
    ops=[(-3,3),(-2,2),(-1,1),(-1,2),(0,0),(0,1),(0,2)]
    out=[]
    for b in sorted(set(X)|set(Y)):
        val=[X.get(b,0),Y.get(b,0),coefficient(ops,b)]
        if out and (len(out)==1 and all(out[0][j]*val[(j+1)%3]==out[0][(j+1)%3]*val[j]for j in range(3))):continue
        if len(out)<2 or det3(out+[val]):
            out.append(val);print(b,val)
        if len(out)==3:break
    print('det',det3(out));assert det3(out)

