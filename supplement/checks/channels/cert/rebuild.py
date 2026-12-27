"""Run all source-level checks on a clean local copy. Windows x64, Python 3.12, C++20."""
import os,sys,time,subprocess
from pathlib import Path
if not __debug__:raise RuntimeError('Run without the Python -O option.')
env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONUTF8='1',PYTHONDONTWRITEBYTECODE='1')
here=Path(__file__).resolve().parent
tests=[
 ('rows',['local.py']),('original',['original.py']),('contacts',['contact.py','--test']),
 ('active',['active.py']),('choose',['select64.py']),('nine',['nine.py']),('ladder',['contact_check.py']),
 ('columns',['allowed.py']),('gram',['grams.py']),('blocks',['blocks_check.py']),
 ('nested',['original_rows.py']),('old_contact',['contact.py','10','95','1','23','12','--file','old_rows.json.gz','--brief']),
 ('charged',['charged.py']),('reference',['replay.py']),
 ('high6',['-c',"import high,small,numpy as np;high.high(6);small.solve(6);assert np.load('klow6.npy').shape==(15,0)"]),
 ('closed',['closed64.py']),('polynomial',['closed64.py','--compact']),
 ('restore',['restore.py']),('restore6',['restore6.py']),('shell',['shell_check.py']),('arithmetic',['quick.py'])]
def run():
 args=sys.argv[1:]or [n for n,c in tests]
 if set(args)-{n for n,c in tests}:raise ValueError('unknown stage name')
 with (here/'rebuild.log').open('w',encoding='utf-8')as log:
  for name,cmd in tests:
   if name not in args:continue
   def record(s):
    print(s,flush=True);print(s,file=log,flush=True)
   start=time.monotonic();record('Start '+name)
   folder=here/'ref' if name=='high6' else here
   with (here/('verify_'+name+'.log')).open('w',encoding='utf-8')as f:
    r=subprocess.run([sys.executable,'-u']+cmd,cwd=folder,env=env,stdout=f,stderr=subprocess.STDOUT)
   if r.returncode:raise RuntimeError('Check verify_'+name+'.log and replay.log for reference inputs')
   record('PASS '+name+' '+str(round(time.monotonic()-start,2))+'s')
  record('PASS all selected checks')
if __name__=='__main__':run()
