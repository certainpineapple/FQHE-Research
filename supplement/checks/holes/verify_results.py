"""Verification of reader-facing formulae, inserted fields, and selected logs.
This is not a replacement for either the full modular rebuild or the general proof.
"""
from pathlib import Path
from subprocess import run, PIPE, STDOUT
import sys,os
from math import comb
from spin import spin_table,dimension,branches

base=Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("enable assertions")
def doc(name):
    return (base/name).read_text(encoding='utf-8-sig').strip()
def step(*args):
    print('RUN',*args,flush=True)
    proc=run([sys.executable,'-B',*args],cwd=base,stdout=PIPE,stderr=STDOUT,env={**os.environ,'PYTHONUTF8':'1','PYTHONDONTWRITEBYTECODE':'1'})
    print(proc.stdout.decode('utf-8','replace').replace('\r\n','\n').strip(),flush=True)
    proc.check_returncode()

# Independent occupation-space character, by direct finite weight expansion.
def product_weights(fs):
    W={0:1}
    for p,j in fs:
        if not p:continue
        T=[{} for _ in range(p+1)]
        T[0]=W
        for x in range(j,-j-1,-2):
            for q in range(p,0,-1):
                for n,v in T[q-1].items():T[q][n+x]=T[q].get(n+x,0)+v
        W=T[p]
    return W
def test_occupations():
    for h in (2,3):
        for m in (16,17,40):
            br=list(branches(h,m)); rows=list(spin_table(h,m,detail=True))[1:]
            n=0
            for p in range(h+1):
                for q in range(h-p+1):
                    l=h-p-q
                    wh=product_weights([(p,m-3),(q,m-1),(l,m+1)])
                    assert sum(wh.values())==comb(m-2,p)*comb(m,q)*comb(m+2,l)
                    b=next(i for i,v in enumerate(br) if v.label.startswith("CF holes "+str((p,q,l))))
                    for row in rows:
                        j=row[1]
                        assert row[8+b]==wh.get(j,0)-wh.get(j+2,0)
                        if p==q==0:assert row[6]==row[8+b]
                    n+=1
            assert n==comb(h+2,2)
            assert sum(row[5]for row in rows)==dimension(h,m)
        print('All layer-resolved exterior-power weights match for h =',h,flush=True)

def test_logs():
    for file,needle in [('nine.log','rank,det (9, 50513)'),('jets9.log','p 65521 rank 27 det mod p 55098'),
        ('decay_certificate.log','joint 4 (1003, 60) (60, 0) null 0'),
        ('constant_triple.log','final 3 0 True'),('triple_direct.log','degree 3 columns 83 rank 83'),
        ('triple_check.log','compared 492 raw entries at p 65521')]:
        assert needle in doc(file),file
    rows=doc('packets.log').splitlines()
    assert len(rows)==18 and all(int(x.split(') ')[1].split()[1])==int(x.split(') ')[1].split()[2]) for x in rows)
    print('Selected finite certificate logs agree with stated sizes and ranks.')
def check_q7():
    import ast
    steps=next(ast.literal_eval(n.iter)for n in ast.parse(doc('_qa_q7/run.py')).body if isinstance(n,ast.For))
    lines=doc('rebuild_q7.log').splitlines()
    passed=[s.split()[1] for s in lines if s.startswith('END ')and ' exit 0 'in s]
    if any(line.startswith('START ') for line in lines):
        # The local rebuild_q7.py wrapper logs one start and exit per stage.
        assert [line.split()[1] for line in lines if line.startswith('START ')]==steps
        assert passed==steps
    else:
        # Unmodified output of rank/run.py, shared with the torus build.
        assert [line for line in lines if line in set(steps)]==steps
        assert lines[-1]=='All rank checks and consistency checks passed.'
    assert not any(line in ('pair','START pair') or line.startswith('END pair ') for line in lines)
    print('q7 current stages in log:',len(steps),flush=True)
    row=next(s for s in lines if 'joint rank, determinant mod' in s)
    print(row)
    assert '65521 65 27 92 'in row
    if (base/'_qa_q7/v141all.npz').exists():
        env={**os.environ,'PYTHONPATH':str(base/'_qa_q7/lib'),'PYTHONDONTWRITEBYTECODE':'1'}
        run([sys.executable,'-B','-c',"import check92 as c; import numpy as np; A=c.compute(); B=np.loadtxt('matrix92.csv',delimiter=',',dtype='int64');print('92x92 equal to supplied table:',np.array_equal(A,B));assert np.array_equal(A,B)"],cwd=base/'_qa_q7',env=env,check=True)
if __name__=='__main__':
    test_occupations()
    step("spin.py","--check")
    step("check_char.py")
    step("check_stable.py")
    step("pair_order.py")
    step("ope.py")
    step("two_fields.py")
    step("polecost.py")
    step("_qa_q7/quick.py")
    test_logs()
    if '--q7' in sys.argv:check_q7()
    print('Requested checks passed.')

