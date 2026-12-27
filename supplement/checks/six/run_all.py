"""Run the complete finite certificates from this directory. No network or data files."""
from pathlib import Path
import subprocess,os,sys,argparse,time
if not __debug__:
 raise SystemExit('Assertions are necessary. Use Python without -O or -OO.')
args=argparse.ArgumentParser(description=__doc__)
args.add_argument('--double',action='store_true',help='Also compare large polynomial determinants with fraction-free elimination (slower).')
args.add_argument('--extra',action='store_true',help='Optional extra direct checks on all six- and nine-variable sample columns.')
def main():
 opt=args.parse_args()
 import flint,sympy,numpy
 print('CPython',sys.version.split()[0],'python-flint',flint.__version__,'SymPy',sympy.__version__,'NumPy',numpy.__version__,flush=True)
 base=Path(__file__).resolve().parent
 env=os.environ.copy()
 env['JAIN_COMPARE_DET']='1' if opt.double else '0'
 env['JAIN_EXTRA_DIRECT']='1' if opt.extra else '0'
 jobs=('sanity.py','source/cap.py','graph_cert.py','ring.py','allowed.py','polar.py','local_extra.py','critical.py',
       'direct_check.py','include5.py','exact_eval.py','kel20.py','kelvin.py')
 t0=time.monotonic()
 for j in jobs:
  print('\n----',j,'----',flush=True)
  t=time.monotonic()
  subprocess.run([sys.executable,'-B','-u',str(base/j)],cwd=base,env=env,check=True)
  print('PASS',j,'elapsed seconds',round(time.monotonic()-t,1),flush=True)
 print('\nAll finite checks passed. Elapsed seconds',round(time.monotonic()-t0,1),flush=True)
if __name__=='__main__':main()
