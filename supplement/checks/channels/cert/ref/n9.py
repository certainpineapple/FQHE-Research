"""The n=3 cap test for the auxiliary term B_(9,72)."""
from cert15 import data
from verify import ops,exact
import numpy as np
import sympy as sp
if not __debug__:raise RuntimeError('Enable assertions')
rows=[(0,1,2,5,8)+t for t in [(10,13,15,18),(10,13,16,17),(10,14,15,17),(11,12,15,18),
        (11,12,16,17),(11,13,14,18),(11,13,15,17),(12,13,14,17)]]
assert all(max(a)>16 and sum(a)==72 for a in rows)
seq=ops(9,72)
assert len(seq)==9 and data(9,72)[1].shape[1]==9
M=exact(9,rows,seq[:8])
d=sp.Matrix(M.tolist()).det()
print("9-electron cap minor over Z", d,"mod 65521",d%65521)
assert d%65521==1542
