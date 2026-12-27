"""Rebuild the local rank certificates in dependency order. Run in this folder."""
import subprocess,sys,os
from pathlib import Path
if not __debug__:raise RuntimeError('Enable assertions')
os.chdir(Path(__file__).resolve().parent)
os.environ.setdefault("OPENBLAS_NUM_THREADS","2")
for f in ['base','disk_verify','check11','check12','check13','check141',
          'u26','lift_extra','cross','prepare','test','lall','t163','build','get',
          'tail','check92','mixed','top','extra9','audit']:
 print(f,flush=True)
 subprocess.run([sys.executable,'-u',f+'.py'],check=True)
print('All rank checks and consistency checks passed.',flush=True)
