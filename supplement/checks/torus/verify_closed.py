"""Rebuild only the original closed-shell checks through paper 11. Python 3.10 or later."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
root=Path(__file__).resolve().parent
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['MKL_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
os.environ['PYTHONUTF8']='1'
programs=['rank/quick','rank/cut6','residue_certificate','low_e1',
          'local9_certificate','extra140','extra141','simple3','small3','full3',
          'critical95','derivative_jet']
def run(name):
    script=root/(name+'.py')
    print('Checking',name,flush=True)
    logs=root/'reports'
    logs.mkdir(exist_ok=True)
    with (logs/(script.stem+'.log')).open('wb') as f:
        subprocess.run([sys.executable,'-u',str(script)],cwd=script.parent,
                       check=True,stdout=f,stderr=subprocess.STDOUT)
    print('pass',name,flush=True)
def main():
    if not __debug__:raise RuntimeError('do not use -O')
    p=argparse.ArgumentParser()
    p.add_argument('--reuse-rank',action='store_true',help='skip rank/run.py after successful verification')
    p.add_argument('--skip-build',action='store_true',help='use previously compiled local libraries')
    args=p.parse_args()
    if not (args.skip_build or args.reuse_rank):
        if os.name!='nt':raise RuntimeError('compile platform-specific libraries and pass --skip-build')
        subprocess.run([str(root/'rank'/'build_all.cmd')],cwd=root/'rank',check=True)
    if not args.reuse_rank:run('rank/run')
    for name in programs:run(name)
    print('All closed-shell checks passed.',flush=True)
if __name__=='__main__':main()


