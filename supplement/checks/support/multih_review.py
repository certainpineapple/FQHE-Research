"""Independent directory replay of referenced 02 certificates.

Extract ../02_qhm/02_qhm_repro.zip into review02 before running. This driver
reuses only the byte-identical dependency stages actually rebuilt in review01.
Rerun with --fresh to take all 22 q7 stages from zero instead. Needs Python
3.12, python-flint, sympy, numpy, MSVC C++20 as in the referenced verifier.
Use --order0 to repeat e=0..11 with the archived elimination order as well.
"""
from pathlib import Path
from zipfile import ZipFile
import ast, hashlib, os, re, subprocess, shutil, sys, time

ROOT=Path(__file__).resolve().parent
WORK=ROOT/'review02'/'02_qhm'
Q=WORK/'_qa_q7'
LOG=ROOT/'review02'/'rerun'
LOG.mkdir(exist_ok=True)
A=ROOT/'review01'/'reference'
FRESH='--fresh' in sys.argv
if not __debug__ or os.getenv('PYTHONOPTIMIZE'):
    raise RuntimeError("Enable assertions")
ENV=dict(os.environ,PYTHONUTF8="1",PYTHONDONTWRITEBYTECODE='1',
         TMP=str(WORK),TEMP=str(WORK),
         PYTHONPATH=os.pathsep.join([str(ROOT/'lib'),os.getenv('PYTHONPATH','')]),
         OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1',OMP_NUM_THREADS='1')
if (ROOT/'lib').is_dir() and not (Q/'lib').exists():
    shutil.copytree(ROOT/'lib',Q/'lib')

def command(key,cwd,args):
    log=LOG/(key+'.log')
    print("RUN",key,flush=True)
    if '--resume' in sys.argv and (LOG/(key+'.ok')).exists():
        print("RESUME",key,flush=True)
        return log.read_text('utf8')
    t=time.monotonic()
    with log.open('wb') as f:
        p=subprocess.run(args,cwd=cwd,env=ENV,stdout=f,stderr=subprocess.STDOUT,
                         creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0))
    text=log.read_text('utf8',errors='replace')
    if p.returncode:
        print(text[-1200:],flush=True)
        p.check_returncode()
    print("PASS",key,round(time.monotonic()-t,2),text.strip().split('\n')[-1][:145],flush=True)
    (LOG/(key+'.ok')).write_text('passed\n','utf8')
    return text

def py(key,cwd,fn,*args):
    return command(key,cwd,[sys.executable,'-B','-u',fn,*args])

def q7():
    seq=next(ast.literal_eval(n.iter) for n in ast.parse((Q/'run.py').read_text('utf-8-sig')).body if isinstance(n,ast.For))
    reuse={'disk_verify','check11','check12','check13','u26','lift_extra','cross','prepare','test','lall','t163','build'}
    if FRESH:
        reuse=set()
    if reuse:
        source=(ROOT/'review01.log').read_text('utf-8-sig')
        assert 'Complete proof run passed.' in source
        for n in reuse:
            assert 'Passed '+n+' in ' in source
        common=0
        for g in ('*.py','*.cpp','*.cmd','*.csv','local/*'):
            for q in Q.glob(g):
                a=A/q.relative_to(Q)
                if not a.is_file():
                    continue
                if q.suffix=='.py' and q.stem in ('run','quick'):
                    continue
                assert q.read_bytes()==a.read_bytes(),q
                common+=1
        assert all((A/(n+'.py')).is_file() for n in reuse)
        print('Verified identical source/input files for reused stages:',common,flush=True)
        data=0
        def digest(path):
            with path.open('rb') as reader:
                return hashlib.file_digest(reader,'sha256').digest()
        for g in ('*.npz','*.npy'):
            for a in A.glob(g):
                if not (Q/a.name).exists():
                    shutil.copyfile(a,Q/a.name)
                assert digest(Q/a.name)==digest(a),a.name
                data+=1
        print('Identical reused arrays:',data,flush=True)
    command('build_q7',Q,['cmd.exe','/d','/c','build_all.cmd'])
    for n in seq:
        if n in reuse:
            print('REUSE FROM 01',n,flush=True)
        else:
            txt=py('q7_'+n,Q,n+'.py')
            if n=='check92':
                assert '65521 65 27 92 57546' in txt
    print('q7 22 stages: new',len(seq)-len(reuse),'reused',len(reuse),flush=True)

def own():
    for n in ['nine','pair_order','packets','fiber','jets9','ope','two_fields','polecost','edge',
              'constant_triple','triple_direct','triple_check','decay_certificate']:
        args=['2','3','-e','7'] if n=='edge' else []
        out=py(n,WORK,n+'.py',*args)
        markers={'nine':['50513'],'jets9':['55098'],'ope':['all principal parts cancel'],
                 'constant_triple':['final 3 0 True'],'triple_direct':['degree 3 columns 83 rank 83'],
                 'triple_check':['492 raw entries'],'decay_certificate':['(23, 0) null 0','(60, 0) null 0']}
        for t in markers.get(n,[]):
            assert t in out,(n,t)
        if n=='edge':
            orig=(WORK/'edge.log').read_text('utf-8-sig')
            def select(s):
                return [x.split() for x in s.splitlines() if x[:2] in ('2 ','3 ') and int(x.split()[1])<=7]
            assert len(select(out))==16 and select(out)==select(orig)
        if n=='packets':
            lines=out.strip().splitlines()
            assert len(lines)==18
            for v in lines:
                a=v.split(') ')[1].split()
                assert a[1]==a[2]
    command('build_modes',WORK,['cmd.exe','/d','/c','build_modes.cmd'])
    for key,lo,hi in [('modes3',0,11),('modes3_high',12,13)]:
        out=command(key,WORK,[str(WORK/'modes.exe'),'3',str(lo),str(hi),'4'])
        old=(WORK/(key+'.log')).read_text('utf-8-sig')
        def norm(x):
            # used and work are the retained pivot sparsity and elimination
            # operations, not invariants. Compare n/rows/nz/rank/dim and
            # every filtered charge count. Keep both raw logs for inspection.
            return [[a for a in v.split() if not a.startswith(('time=','build=','pivterms=','ops='))]
                    for v in x.strip().splitlines() if 'rank=' in v]
        assert len(norm(out))==hi-lo+1 and norm(out)==norm(old),key
        for v in norm(out):
            data={a.split('=')[0]:int(a.split('=')[1]) for a in v if '=' in a}
            assert data['dim']==data['n']-data['rank']==sum(int(a.split(':')[1]) for a in v if ':' in a)
        print('Matched stable dimensions and per-sector counts',lo,hi,flush=True)
    if '--order0' in sys.argv:
        out=command('modes3_order0',WORK,[str(WORK/'modes.exe'),'3','0','11','0'])
        old=(WORK/'modes3.log').read_text('utf-8-sig')
        def fields(s):
            return [[a for a in v.split() if not a.startswith(('time=','build='))]
                    for v in s.strip().splitlines() if 'rank=' in v]
        assert len(fields(out))==12 and fields(old)==fields(out)
        print('Order 0 reproduced every non-timing field, e=0..11',flush=True)
    out=py('verify_results',WORK,'verify_results.py','--q7')
    assert '92x92 equal to supplied table: True' in out and 'Requested checks passed.' in out

if __name__=='__main__':
    q7()
    own()
    print('Program checks passed. The q7 pair step is diagnostic only.')
    print('Use the 01 replacement in locality_bridge.md, not the 7=7 test.')

