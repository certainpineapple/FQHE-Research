"""Rebuild the shared Jain37_q7 lemmas from its source, keeping all products private."""
from pathlib import Path
import os,sys,subprocess,time,hashlib
root=Path(__file__).resolve().parent
ref=root/'ref'
def run(parts):
 os.environ.update(OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONUTF8='1',PYTHONDONTWRITEBYTECODE='1')
 log=root/'replay.log'
 with log.open('w',encoding='utf-8') as f:
  for s in parts:
   def msg(line):
    print(line,flush=True);print(line,file=f,flush=True)
   tic=time.monotonic()
   msg('Rebuilding '+s)
   proc=subprocess.Popen([sys.executable,'-u',s+'.py'],cwd=ref,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf-8')
   for line in proc.stdout:
    f.write(line);f.flush()
   if proc.wait(): raise RuntimeError('Check '+s+' in '+str(log))
   msg('PASS '+s+' '+str(round(time.monotonic()-tic,2))+'s')
  msg('All selected q7 steps passed.')
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Enable assertions')
 run(sys.argv[1:] or 'base disk_verify check11 check12 prepare test lall t163 build get tail mixed top extra9 audit'.split())
