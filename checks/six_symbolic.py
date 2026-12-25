"""Closed-form local six-row check over Z[p]. Only binomial coefficients 0,1 occur."""
import itertools
import sympy as s

p=s.symbols("p", positive=True, integer=True)
shifts=(-1,0,0,1,1,2)
def local(column,i,j):
    m=(0,p-1,2*p+i,3*p+1-i,4*p+1+j,5*p+2-j)
    val=0
    for rows in itertools.permutations(range(6)):
        dr=[shifts[k] for k in rows]
        # Equality of the lowest prefix total forces the minimal row sets.
        if sum(dr[:2])!=-1 or sum(dr[:4])!=0:
            continue
        inputs=[x-y for x,y in zip(m,dr)]
        transfers=[s.expand(inputs[2*g]-2*g*p) for g in range(3)]
        if any(c<0 for c in transfers):continue
        assert all(c in (0,1) for c in transfers)
        sign=(-1)**sum(u>v for u,v in itertools.combinations(rows,2))
        coeff=sign*(-p)**sum(transfers)
        for row,a in zip(rows,inputs):
            if row in (0,2,4) or (row==5 and column==1):
                coeff*=a
        val+=coeff
    return s.factor(val)

cols=[]
for column in (0,1):
    a,b,e,c=[local(column,i,j) for i,j in itertools.product((0,1),repeat=2)]
    assert s.expand(e+(p+5)*a)==0
    cols.append(s.Matrix([a,b,c]))
    print("column",column,list(cols[-1]))
cross=cols[0].cross(cols[1])
normal=s.Matrix([-4*(p-1)**2*(2*p+1),9*p**3+43*p**2+19*p+1,(3*p+1)**2])
common=s.factor(cross[2]/normal[2])
assert all(s.expand(row)==0 for row in cross-common*normal)
print("cross = (", common, ") times Eq. 22 normal")
