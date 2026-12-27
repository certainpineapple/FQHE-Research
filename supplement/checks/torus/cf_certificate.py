"""Exact arithmetic for the five-particle readout and its pinned restrictions.
Requires only the Python 3 standard library, together with cf_jets.py.
"""
from cf_jets import coeffs, mul

def trim(v):
    v=list(v)
    while v and v[-1]==0:v.pop()
    return v
def subtract(a,b):
    return trim([(a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0)
                for i in range(max(len(a),len(b)))])
def shape(h,pin=False):
    rows=[(r,m+int(pin and r==h)) for r in range(3)
          for m in range(2-int(r==h))]
    C=coeffs(rows)
    assert all(sum(a)==16+h+int(pin) for a in C)
    return {a[3:]:trim(v) for a,v in C.items() if a[:3]==(0,1,2)}
def proof():
    if not __debug__:raise RuntimeError('Use python without -O')
    for n,d in [(2,4),(3,132)]:
        assert coeffs([(r,0) for r in range(n)])[tuple(range(n))][0]==d
    C=[shape(i) for i in range(3)]
    D=[shape(i,True) for i in range(3)]
    print('orders 6,7,8',C)
    print('pinned orders 7,8,9',D)
    assert C==[{(5,8):[22392],(6,7):[-87552]},
               {(5,9):[-3240],(6,8):[9360]},
               {(6,9):[684],(7,8):[-2580]}]
    assert D==[{(5,9):[-3528,3240],(6,8):[10080,-9360]},
               {(6,9):[792,-1368],(7,8):[-2952,5160]},{}]
    for h,det in enumerate((-362880,-24192)):
        i,j=sorted(D[h])
        v=subtract(mul(D[h][i],C[h+1][j]),mul(D[h][j],C[h+1][i]))
        print('det',h,v)
        assert v==[det]
if __name__=='__main__':proof()

