"""Sequential independent run in a private copy of the supplied q7 package.
The copy should contain *.py, *.csv, *.cpp, the rebuilt binaries, local/*,
and a compatible installation of python-flint (in lib or site-packages).
Do not run the package's scripts in the shared source folder.
"""
from pathlib import Path
import os,sys,subprocess,time,ast
base=Path(__file__).resolve().parent
work=base/'_qa_q7'
names=next(ast.literal_eval(n.iter)for n in ast.parse((work/'run.py').read_text(encoding='utf-8-sig')).body if isinstance(n,ast.For))
env={**os.environ,'TMP':str(work),'TEMP':str(work),'PYTHONDONTWRITEBYTECODE':'1','OPENBLAS_NUM_THREADS':'1','MKL_NUM_THREADS':'1','PYTHONPATH':str(work/'lib')}
out=base/'rebuild_q7.log'
with out.open('ab' if sys.argv[1:] else 'wb')as f:
    for task in (names[names.index(sys.argv[1]):] if sys.argv[1:] else names):
        t=time.monotonic()
        f.write(('START '+task+'\n').encode());f.flush()
        print('Start',task,flush=True)
        proc=subprocess.run([sys.executable,'-B','-u',task+'.py'],cwd=work,env=env,stdout=f,stderr=f,creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0))
        elapsed=round(time.monotonic()-t,2)
        f.write(('END '+task+' exit '+str(proc.returncode)+' elapsed '+str(elapsed)+'\n').encode());f.flush()
        print('End',task,proc.returncode,elapsed,flush=True)
        proc.check_returncode()

