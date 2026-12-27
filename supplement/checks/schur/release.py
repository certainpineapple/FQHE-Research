"""Build a portable research bundle after the certificate and layout checks."""
from pathlib import Path
import ast, hashlib, json, re, zipfile
if not __debug__: raise RuntimeError("Assertions must be enabled.")
root=Path(__file__).resolve().parent


def read(name):
    return (root/name).read_text('utf-8-sig')


def run():
    tree=ast.parse(read('render.py'))
    data=next(ast.literal_eval(stmt.value) for stmt in tree.body if isinstance(stmt,ast.Assign)
              and getattr(stmt.targets[0],'id',None)=='content')
    chapters=[name+'.md' for name,_ in data]
    assert len(chapters)==12 and len(set(chapters))==len(chapters)
    sections=[read(name).strip() for name in chapters]
    manuscript='# 三层 Jain 态的静态 Schur 补与局域性\n\n'+'\n\n'.join(sections)+'\n'
    assert list(map(int,re.findall(r'^## (\d+)　',manuscript,re.M)))==list(range(1,39))
    assert list(map(int,re.findall(r'\\tag\{(\d+)\}',manuscript)))==list(range(1,107))
    for pat,m in [(r'第 (\d+) 节',38),(r'式 \((\d+)\)',106)]:
        assert all(1<=int(x)<=m for x in re.findall(pat,manuscript))
    assert '21h+38' not in manuscript and 'b\\ge2h+6' in manuscript
    assert '2h+6' in read('README.md')
    assert not any(k in manuscript for k in ('TODO','FIXME','TBD'))
    merged='Jain37_Schur.md'
    (root/merged).write_text(manuscript,encoding='utf8')
    html=read('Jain37_Schur.html')
    assert '磁平移和实际距离的衰减' in html and '固定体数误差' in html
    assert len(re.findall(r'id="eq\d+"',html))==106
    assert len(re.findall(r'id="sec\d+"',html))==38
    assert 'katex-error' not in html
    for line in manuscript.splitlines():
        if line.startswith('## '):
            number=int(re.match(r'## (\d+)',line)[1])
            body=html.split(f'<h2 id="sec{number}">',1)[1].split('</h2>',1)[0]
            assert all(part in body for part in re.split(r'\\\(.*?\\\)',line[3:]))
    log=read('verification.log')
    assert log.strip().endswith('All certificate modules passed.')
    for marker in ('all m >= 350','All 401 substitutions passed.','58 x 9 exact rank 7',
                   'all entries exact','27 rank-evaluator entries','All fixed block certificates passed.'):
        assert marker in log
    layout=[json.loads(x) for x in read('layout.log').splitlines() if x.strip()]
    assert len(layout)==2 and sorted(x['w'] for x in layout)[0]>=1200
    for x in layout:
        assert x['k']==html.count('class="katex"') and x['sections']==38
        assert x['eq']==html.count('class="eq"')
        assert not any(x[k] for k in ('overflow','fonts','links','texerrors','small','heading'))
    names=['README.md','Jain37_Schur.html',merged]+chapters+[
        'verify.py','ideal_checks.py','charge_checks.py','blocks.py','energy_checks.py',
        'growth_check.py','pair_interpolation.py','independent_checks.py','block_certificates.py',
        'block_ranks.cpp','render.py','proof_style.inc','desktop_check.py','release.py',
        'requirements.txt','verification.log','layout.log']
    assert len(set(names))==len(names)
    name='Jain37_Schur_bundle.zip'
    entries={filename:(root/filename).read_bytes() for filename in names}
    manifest=''.join(hashlib.sha256(buf).hexdigest()+'  '+filename+'\n' for filename,buf in entries.items())
    entries['SHA256SUMS.txt']=manifest.encode()
    with zipfile.ZipFile(root/name,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as out:
        for key,value in entries.items(): out.writestr(key,value)
    with zipfile.ZipFile(root/name) as check:
        assert check.testzip() is None
        assert set(check.namelist())==set(entries)
        for key,value in entries.items(): assert check.read(key)==value
    print('Chapters',len(chapters),'sections',38,'equations',106,'bytes',len(manuscript.encode()))
    print('Verified archive',name,'entries',len(entries),'bytes',(root/name).stat().st_size)


if __name__=='__main__': run()
