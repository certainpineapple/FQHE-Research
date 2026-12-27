"""Standalone Windows verifier for the 3/7 single-hole proof.

Run python rebuild.py in the extracted package. The first rebuild does not
read any .npy, .npz, .dll or .exe shipped as a precomputed proof.
The optional --extra switch repeats the obstruction with different recurrences
and checks raw Slater and physical orbital formulas, including a diagnostic
for the superseded two-electron test. See README.md.
"""
from pathlib import Path
import os,sys,subprocess,argparse,time
root=Path(__file__).resolve().parent
ref=root/'reference';cert=root/'cert'
if not __debug__ or os.getenv('PYTHONOPTIMIZE'):
    raise SystemExit('Please enable Python assertions (no -O).')
if sys.version_info<(3,10):
    raise SystemExit('Python 3.10+ is required.')
def steps(extra):
    yield 'build_ref',ref,['cmd.exe','/d','/c','build_all.cmd']
    yield 'build_cert',cert,['cmd.exe','/d','/c','compile.cmd']
    for name in ['arithmetic','groups_exact','mixedsmall','check_jets','local_start']:
        yield name,cert,[sys.executable,'-u',f'{name}.py']
    for name in ['disk_verify','check11','check12','check13','u26',
                 *(['lift_extra'] if extra else []),'cross',
                 'prepare','test','lall','t163','build']:
        yield name,ref,[sys.executable,'-u',f'{name}.py']
    for name in ['base14','local_bounds','five','upper_low','pencil','upper_top',
                 'compare','checks',*(['pair_audit'] if extra else []),
                 'prefix','cf_spin',*(['check_maps','check_spin','physical11'] if extra else [])]:
        yield name,cert,[sys.executable,'-u',f'{name}.py']
# In addition to assertions in each script, compare key logs with the article.
targets={
 'check11':['after10 114 (30538, 9)','after10 115 (40307, 30)',
            'after10 116 (52295, 76)','after10 117 (65990, 201)',
            'ker (201, 12)','max rank 0 12 12'],
 'check12':['after triple (188924, 29)','(29, 0)'],
 'check13':['after triple (145845, 84)','(84, 53)'],
 'u26':['done (154140, 255)'],
 'cross':['141 (53, 0)','142 (255, 0)'],
 'prepare':['137 (','138 (','139 (','140 ('],
 'lall':['163 (1, 1) (1, 1)','164 (9, 3) (3, 3)','165 (24, 9) (9, 9)','166 (70, 30) (30, 30)'],
 'base14':['dimension upper bound 0','dimension upper bound 3'],
 'local_bounds':['2580 156 156','3547 236 236','2682 228 228','27830 356',
                 'l 3 -1 313 0 198 1 96','l 2 -1 60 0 3 1 0','All four local exclusions proved.'],
 'five':['3694 143 143','3581 21 21','3365 222 222','3499 94 94','2031 210 210',
         '2195 123 123','816 118 118','220 46 46','All mixed-sector kernels vanish.'],
 'pencil':['kernel bound at every parameter 2','kernel bound at every parameter 1'],
 'upper_top':['194940*h**2 + 116793*h + 18542'],
 'checks':['All cross-checks passed.'],
 'pair_audit':['exact 7','difference 7','exact 9','difference 10'],
 'prefix':['All nine minor checks passed.'],
 'cf_spin':['Symbolic cancellation of L_+ in both formulas passed.'],
 'check_maps':['Slater and formal calculations agree over the integers.'],
 'check_spin':['Spin coefficient checks passed.'],
 'physical11':['determinant mod 65521 = 21712'],
}
def check_markers(name,log):
    absent=[w for w in targets.get(name,[]) if w not in log]
    if absent:raise RuntimeError(f'{name}: missing output: {absent}')
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--list',action='store_true',help='Show stages only')
    ap.add_argument('--from-stage',metavar='NAME',help='Resume a partial build, using files generated earlier')
    ap.add_argument('--until',metavar='NAME',help='Stop after this stage')
    ap.add_argument('--extra',action='store_true',help='Also run the second obstruction test and the old-rank diagnostic')
    args=ap.parse_args()
    jobs=list(steps(args.extra))
    names=[k for k,_,_ in jobs]
    if args.list:
        for i,(name,cwd,argv) in enumerate(jobs,1):print(f'{i:2}. {name}   [{cwd.name}]')
        return
    for value in [args.from_stage,args.until]:
        if value and value not in names:ap.error('Unknown stage: '+value)
    a=names.index(args.from_stage) if args.from_stage else 0
    b=1+names.index(args.until) if args.until else len(names)
    if a>=b:ap.error('Empty stage range.')
    logdir=root/'rerun'
    logdir.mkdir(exist_ok=True)
    env=os.environ.copy()
    env.update(PYTHONDONTWRITEBYTECODE='1',PYTHONUTF8='1',PYTHONIOENCODING='utf-8',
               OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1',OMP_NUM_THREADS='1')
    env['PYTHONPATH']=str(ref)+os.pathsep+env.get('PYTHONPATH','')
    for i,(name,cwd,command) in enumerate(jobs[a:b],1+a):
        print(f'[{i}/{len(jobs)}] {name}',flush=True)
        t0=time.perf_counter()
        lines=[]
        with (logdir/f'{name}.log').open('w',encoding='utf8') as g:
            with subprocess.Popen(command,cwd=cwd,env=env,stdout=subprocess.PIPE,
                 stderr=subprocess.STDOUT) as run:
                for raw in run.stdout:
                    try:line=raw.decode('utf8')
                    except UnicodeDecodeError:line=raw.decode('gb18030','replace')
                    line=line.rstrip()
                    print(line,file=g,flush=True);print(line,flush=True)
                    lines.append(line)
                code=run.wait()
        if code:raise SystemExit(f'{name} failed with {code}. See rerun/{name}.log')
        check_markers(name,'\n'.join(lines))
        print(f'Passed {name} in {time.perf_counter()-t0:.2f}s.',flush=True)
    msg='Complete proof run' if a==0 and b==len(names) else 'Requested stage range'
    print(msg+' passed.',flush=True)
if __name__=='__main__':main()