"""Re-execute only the model routines used in JK14 (sufficiency). No input tables."""
import os, sys, hashlib, time, contextlib, io
from pathlib import Path
for name in ["OMP_NUM_THREADS","MKL_NUM_THREADS","OPENBLAS_NUM_THREADS","NUMEXPR_NUM_THREADS"]:
    os.environ[name]="1"
root=Path(__file__).resolve().parent.parent/'kernel'
sys.path.insert(0,str(root))
import verify_followup as vf, ward_full as wf, lift, check, flint, numpy, res_space as rs
flint.ctx.threads=1
assert __debug__
print('Machine run: original routines for JK14 (sufficiency) only.',sys.version.split()[0],numpy.__version__,flint.__version__,'threads',flint.ctx.threads)
for name in 'check verify_followup selector ward_full res_mixed res_space lift bounds fuse exact cert jets local'.split():
    src=root/(name+'.py')
    print(hashlib.sha256(src.read_bytes()).hexdigest(),src.name)
start=time.monotonic()
def progress(tag):
    print('seconds',round(time.monotonic()-start,2),tag,flush=True)
assert all(vf.P%i for i in range(2,int(vf.P**.5)+1))
for k,e in [(6,2),(9,1),(12,2),(14,3)]:
    for q in (1,3): check.interpolate_check(k,e,q)
vf.verify_jets()
progress('basis formulas')
# In the original shell function, only the final call to ward() is for the
# distinct theorem B (no selector). Do not run it.
wf.ward=lambda f:print('omit theorem B Ward pencil')
vf.shell()
assert vf.top9().dim==29
progress('unmerged bounds and the selector')
vf.rs.points=vf.grids
R=vf.Core(9)
R.kernel()
print('largest external excesses outside shell()',R.need)
assert all(e<={7:2,8:3,9:5}[l] for l,e in R.need.items())
progress('merged systems')
# verify_followup.low() excluding the last, nine-body-only auxiliary case.
for k,j,b in [(6,0,14),(7,0,21),(8,0,30),(9,0,40),(6,1,12),(7,1,19),
              (8,1,28),(9,1,38),(7,2,19),(8,2,27)]:
    for d in range(vf.deg(k),b): assert vf.test(k,j,d)
for k,b in [(2,0),(3,1),(4,4),(5,8),(6,13),(7,20)]:
    for d in range(vf.deg(k),b): assert vf.test(k,2,d,k==7,gamma=-1)
assert vf.test(8,1,28,alpha=8,pair=15,hw=True)
assert vf.test(9,1,38,alpha=9,hw=True)
progress('conditional low ranks')
lift.lift()
progress('transfer and physical cap')
print('PASS JK14 (sufficiency) routine rerun')
