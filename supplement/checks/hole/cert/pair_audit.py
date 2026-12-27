"""Run the legacy and degree-corrected Laurent tests without editing either source.
Optional diagnostic only. The main proof never uses collapse from 5 to 2.
"""
from pathlib import Path
import boundary as b
import sympy as sp

original=b.dmin
def corrected(k):
    return sum(([-2,-1,-1]+[j//3-1 for j in range(3,k)])[:k])
def run(mode,expected):
    b.dmin=mode
    b.contract.cache_clear()
    source=Path(b.__file__).with_name('pair.py').read_text(encoding='utf8')
    source,sep,last=source.rpartition('assert Z.rank()')
    assert sep and last.endswith('==7\n') or (sep and last.endswith('==7'))
    ns={'__name__':'__diagnostic__'}
    print('dmin(2) =',b.dmin(2),flush=True)
    exec(compile(source,'pair.py','exec'),ns)
    W=ns['W']
    actual=ns['Z'].rank(),sp.Matrix(W[:-2]+[[x-y for x,y in zip(*W[-2:])]]).rank()
    assert actual==expected,(actual,expected)
if __name__=='__main__':
    try:
        assert corrected(2)==-3 and original(2)==-4
        for k in range(5,20):
            assert corrected(k)-corrected(k-3)==k-6
        run(original,(7,7))
        run(corrected,(9,10))
    finally:
        b.dmin=original
        b.contract.cache_clear()
    print('The old equal-rank step cannot be used. No source files were changed.')
