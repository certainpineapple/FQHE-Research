"""Replay the exact source computations serially, in this directory only.
Run with python -B -X utf8 jk9.py (UTF-8).
"""
from pathlib import Path
import os,sys,subprocess,hashlib,re
here=Path(__file__).resolve().parent
src=Path(__file__).resolve().parent.parent/'kernel'
assert __debug__ and src.is_dir()
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS','RAYON_NUM_THREADS'):
    os.environ[key]='1'
import flint
assert flint.ctx.threads==1
print("Python",sys.version,"python-flint",flint.__version__,"threads",flint.ctx.threads)
for file in ('pair_local.py','pair_all_linear.py','pair_all_gb.py','pair_all_templates.py'):
    print(file,hashlib.sha256((src/file).read_bytes()).hexdigest())
def replay(file,*args):
    print('REPLAY',file,*args,flush=True)
    lines=[]
    with subprocess.Popen([sys.executable,'-X','utf8','-B','-u',str(src/file),*args],
                         cwd=here,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                         encoding='utf8',text=True) as proc:
        for line in proc.stdout:
            lines.append(line.strip())
            print(line.strip(),flush=True)
        if proc.wait(): raise SystemExit(f'FAILED {file} {args}')
    return lines
l=replay('pair_all_linear.py')
assert len([s for s in l if s.startswith('cofactor') and s.endswith('gaps []')])==5
l=replay('pair_all_gb.py')
assert all(s.endswith(' 0') for s in l if ' Q ' in s)
assert sum(int(s.split()[4]) for s in l if ' Q ' in s)==1+6+26+99+352
count=0
for k,(p,q) in enumerate(((6,0),(67,0),(543,28),(3810,1408)),6):
    l=replay('pair_all_templates.py',str(k),'exact')
    totals=[tuple(map(int,s.split()[-2:])) for s in l if 'exact passed' in s]
    assert tuple(map(sum,zip(*totals)))==(p,q)
    count+=p+q
assert count==5862
print('COMPLETE exact characteristic-zero template identities',count,flush=True)
