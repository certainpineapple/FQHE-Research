"""Reproduce selected exact witnesses for JK14, each in its own process."""
from pathlib import Path
import sys,os,subprocess
here=Path(__file__).resolve().parent
env=dict(os.environ,PYTHONIOENCODING='utf-8',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1',OMP_NUM_THREADS='1')
if not __debug__ or os.environ.get("PYTHONOPTIMIZE","0") not in ("0",""):raise SystemExit('Enable Python assertions')
tests=('jk9_ranks','jk9','jk9_grid','jk10_ranks','jk10','jk10_images')
failed=[]
for k in tests:
    print('RUN',k,flush=True)
    p=subprocess.run([sys.executable,'-B','-u',str(here/(k+'.py'))],cwd=here,env=env)
    print('FAIL' if p.returncode else 'PASS',k,flush=True)
    if p.returncode:failed.append(k)
if failed:raise SystemExit('Failed '+', '.join(failed))
print('Completed',len(tests),'checks.')
