"""Replay the 09 locality calculations and check the archived certificates.

Python 3.12.  With no flags only the standard library is needed.  The
long Windows replay always has its own directory under this script's parent.
"""
from pathlib import Path
from zipfile import ZipFile
from hashlib import sha256
from tempfile import mkdtemp
import argparse, os, re, shutil, subprocess, sys

ROOT = Path(__file__).resolve().parent
A = ROOT.parent/'01_qh1'/'Jain37_qh1_cert.zip'
B = ROOT.parent/'02_qhm'/'02_qhm_repro.zip'
ARCHIVES = {
    A:'6ec4e63fd815b8a1bbffefa59da925bb57433fe24a6f13ec433ec5851dc72c2d',
    B:'1766c5b2174b578f643e60b142ee304c856af812f45385d79bd210e204cc2a40',
}
ENV = dict(os.environ, PYTHONUTF8='1', PYTHONDONTWRITEBYTECODE='1',
           PYTHONIOENCODING='utf-8', OPENBLAS_NUM_THREADS='1',
           MKL_NUM_THREADS='1', OMP_NUM_THREADS='1')
if (ROOT/'lib').is_dir():
    ENV['PYTHONPATH'] = os.pathsep.join([str(ROOT/'lib'), ENV.get('PYTHONPATH','')])
for key in ['JAIN_HTML','JAIN_KATEX']:
    ENV.pop(key,None)

def read(p):
    return p.read_text(encoding='utf-8-sig').strip()

def run(*args,cwd=ROOT):
    result = subprocess.run([sys.executable,'-B','-u',*args],env=ENV,cwd=cwd,
                            check=True,capture_output=False,stdout=subprocess.PIPE)
    return result.stdout.decode('utf-8-sig').replace('\r\n','\n').strip()

def local_checks(test_slice):
    for name in ['charged_check','spin_check','insertion_check','row_check','every_check',
                 'ray_check','pin_check','pin_direct','multi_check','mark_check','derivative_pin','derivative_direct','jet_check','direct_check','colored_check',
                 'fixed_check','slots_check','invariant_check','joint_check','second_check','glue_check','last_check','six_check','residue_check'] + (
            ['slice_audit'] if test_slice else []):
        args=['--inside','--rays'] if name=='slice_audit' else []
        text=run(name+'.py',*args)
        if name=='slice_audit':
            assert text==read(ROOT/'slice_rays.log'),(name,text)
            old=read(ROOT/'slice_audit.log').splitlines()
            assert text.splitlines()[:len(old)-1]+text.splitlines()[-1:]==old
        else:
            assert text==read(ROOT/(name+'.log')), (name,text)
        print('Recomputed and matched',name,flush=True)
    assert run('joint_check.py','--all')==read(ROOT/'joint_check_full.log')
    print('Verified all 65846 joint selector coefficients by independent recurrence.',flush=True)
    if test_slice:
        assert run('slots_check.py','--extended')==read(ROOT/'slots_check_extended.log')
        print('Recomputed and matched slots_check --extended',flush=True)

def archive_checks():
    for path,h in ARCHIVES.items():
        assert sha256(path.read_bytes()).hexdigest()==h,path
        with ZipFile(path) as z:
            assert z.testzip() is None
            assert len(set(z.namelist()))==len(z.namelist())
            for n in z.namelist():
                assert '\\' not in n and '..' not in n.split('/') and ':' not in n and not n.startswith('/'), n
        print('Reference archive SHA-256 and CRC matched',path.name)
    single = read(ROOT/'review01.log')
    jobs = re.findall(r'^Passed (\w+) in ',single,re.M)
    assert len(set(jobs))==len(jobs)==33 and 'Complete proof run passed.' in single
    for n in jobs:
        assert read(ROOT/'review01'/'rerun'/(n+'.log'))
    pair = read(ROOT/'review01'/'rerun'/'pair_audit.log')
    assert 'dmin(2) = -3\nexact 9\ndifference 10' in pair
    assert 'determinant mod 65521 = 21712' in read(ROOT/'review01'/'rerun'/'physical11.log')
    multi = ROOT/'review02'/'rerun'
    assert '65521 65 27 92 57546' in read(multi/'q7_check92.log')
    assert '92x92 equal to supplied table: True' in read(multi/'verify_results.log')
    tail = read(multi/'q7_tail.log')
    assert 'high 8 (42, 38)' in tail and '8 lift (38, 0)' in tail
    def fields(raw,keep_process):
        skip=('time=','build=') if keep_process else ('time=','build=','ops=','pivterms=')
        return [[x for x in line.split() if not x.startswith(skip)]
                for line in raw.splitlines() if 'rank=' in line]
    with ZipFile(B) as z:
        for key,hi in [('modes3',11), ('modes3_high',13), ('modes3_order0',11)]:
            order0=key.endswith('_order0')
            src=key.removesuffix('_order0')
            ref=z.read('02_qhm/'+src+'.log').decode('utf-8-sig')
            values=fields(read(multi/(key+'.log')),order0)
            assert values==fields(ref,order0),key
            series=[]
            for v in values:
                numbers={s.split('=')[0]:int(s.split('=')[1]) for s in v if '=' in s}
                assert numbers['dim']==numbers['n']-numbers['rank']==sum(int(s.split(':')[1]) for s in v if ':' in s)
                series.append(numbers['e'])
            assert series==list(range(12 if hi==13 else 0,hi+1))
    print('Archived results checked: 33 stages, 14 charge sectors, second order for 12.')
    print('Diagnostic only: at dmin(2)=-3 the two ranks differ (9 and 10). See locality_bridge.md.')

def prepare():
    folder=Path(mkdtemp(prefix='replay_',dir=ROOT))
    for zipfile,dest in [(A,'review01'),(B,'review02')]:
        with ZipFile(zipfile) as z:
            z.extractall(folder/dest)
    shutil.copyfile(ROOT/'multih_review.py',folder/'multih_review.py')
    a=folder/'review01'
    b=folder/'review02'/'02_qhm'
    seq=run('rebuild.py','--extra','--list',cwd=a)
    assert len(seq.splitlines())==33 and (b/'_qa_q7'/'run.py').is_file()
    assert (b/'verify_results.py').is_file() and (b/'build_modes.cmd').is_file()
    print('Prepared independent 01/02 working tree',folder,flush=True)
    return folder

def live(cwd,log,*args):
    env=dict(ENV,TMP=str(cwd),TEMP=str(cwd))
    with log.open('wb') as writer, subprocess.Popen(
            [sys.executable,'-B','-u',*args],cwd=cwd,env=env,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT) as proc:
        for line in proc.stdout:
            writer.write(line)
            writer.flush()
            print(line.decode('utf8',errors='replace').rstrip(),flush=True)
        if proc.wait()!=0:
            raise RuntimeError('See '+str(log))

def main():
    if not __debug__ or os.getenv('PYTHONOPTIMIZE'):
        raise SystemExit('Enable assertions, do not use -O or -OO.')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--slice',action='store_true',help='Also run raw slice tests (numpy, python-flint).')
    p.add_argument('--html',action='store_true',help='Regenerate the offline HTML with Node.js and compare bytes.')
    group=p.add_mutually_exclusive_group()
    group.add_argument('--prepare',action='store_true',help='Extract both input archives in a new directory and list the 01 stages.')
    group.add_argument('--references',action='store_true',help='Long Windows rebuild from the two original zip archives.')
    p.add_argument('--fresh',action='store_true',help='In the long rebuild, execute all 22 q7 stages again.')
    args=p.parse_args()
    if args.fresh and not args.references:
        p.error('--fresh requires --references')
    if args.references and os.name!='nt':
        p.error('The referenced build scripts use MSVC on Windows.')
    local_checks(args.slice)
    archive_checks()
    if args.html:
        page=ROOT/'Jain37_locality.html'
        if page.is_file():
            print(run('make_locality.py','--check'))
            print('Offline HTML reproduced byte for byte.')
        else:
            print(run('make_locality.py'))
    if args.prepare or args.references:
        f=prepare()
        if args.references:
            live(f/'review01',f/'review01.log','rebuild.py','--extra')
            live(ROOT,f/'joint_tables.log','joint_tables.py',str(f/'review01'/'reference'))
            live(f,f/'multih_review.log','multih_review.py','--order0',*(['--fresh'] if args.fresh else []))
    print('All requested checks passed.')

if __name__=='__main__':
    main()

