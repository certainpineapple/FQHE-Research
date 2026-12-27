"""Package the proof and small input files without binaries or evolving caches."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile,ZIP_DEFLATED
import re,ast,sys
base=Path(__file__).resolve().parent
def rel(p):return p.relative_to(base).as_posix()
def add_dir(src,wanted):
    return [f for f in src.iterdir() if f.is_file() and f.suffix in wanted]
def files():
    entries=add_dir(base,{'.md','.html','.py','.cpp','.cmd','.json','.log','.cjs'})
    loc=base/'_qa_q7'
    entries+=add_dir(loc,{'.md','.py','.cpp','.cmd','.csv'})
    entries+=add_dir(loc/'local',{'.csv','.json'})
    entries+=add_dir(base/'sources',{'.md'})
    entries+=[x for x in (base/'render_lib').rglob('*') if x.is_file()]
    return sorted(entries,key=rel)
def verify(stored):
    assert len(stored)==len(set(stored))
    for fn in stored:
        if fn.endswith('.py'):
            ast.parse(stored[fn].decode('utf-8-sig'),filename=fn)
    html=stored['Jain37_qhm.html'].decode()
    assert html.count('<section id=')==26
    assert 'BROKENFORMULA' not in html and 'KXEXPR' not in html
    ids=re.findall(r' id="([^"]+)"',html)
    assert len(ids)==len(set(ids))
    hrefs=re.findall(r' href="([^"]+)"',html)
    for ref in hrefs:
        assert ref[1:] in ids if ref.startswith('#') else ref in stored, ref
    from html.parser import HTMLParser
    class Body(HTMLParser):
        def __init__(self):
            super().__init__()
            self.depth=0;self.tags=[];self.buf=''
        def handle_starttag(self,t,attrs):
            if t=='main':self.depth=1
            elif t=='math':self.depth+=1
            elif t=='table':self.tags.append(0)
            elif t=='tr':self.tags[-1]+=1
        def handle_endtag(self,t):
            if t=='main':self.depth=0
            if t=='math':self.depth-=1
        def handle_data(self,d):
            if self.depth==1:self.buf+=d
    page=Body();page.feed(html);page.close()
    assert sum(page.tags)>15 and '额外零模' in page.buf
    assert '65、源列秩 27、联合秩 92' in page.buf
    for f in ['README.md','handoff.md','verification.md']:
        for ref in re.findall(r'\]\(([^()\n]+\.(?:md|py|log|json|cpp))\)',stored[f].decode('utf-8-sig')):
            assert ref in stored,ref
    for s in ['END audit exit 0','joint rank, determinant mod 65521 65 27 92 57546']:
        assert s in stored['rebuild_q7.log'].decode()
    assert '92x92 equal to supplied table: True' in stored['verify_results.log'].decode()
    print('HTML table count',len(page.tags),'rows',sum(page.tags),'all',len(hrefs),'links OK')
    print('26 chapters and proof scripts checked')
def package():
    entries=files()
    stored={rel(p):p.read_bytes() for p in entries}
    verify(stored)
    manifest=''.join(sha256(d).hexdigest()+'  '+k+'\n' for k,d in stored.items()).encode('utf-8')
    (base/'SHA256SUMS.txt').write_bytes(manifest)
    out=base/'02_qhm_repro.zip'
    with ZipFile(out,'w',compression=ZIP_DEFLATED,compresslevel=6) as z:
        for key,data in stored.items():z.writestr('02_qhm/'+key,data)
        z.writestr('02_qhm/SHA256SUMS.txt',manifest)
    with ZipFile(out) as z:
        assert z.testzip() is None
        for key,d in stored.items():assert z.read('02_qhm/'+key)==d
        assert z.read('02_qhm/SHA256SUMS.txt')==manifest
    print('Verified all',len(stored)+1,'archive members, bytes',out.stat().st_size)
    print('zip SHA256',sha256(out.read_bytes()).hexdigest())
if __name__=='__main__':package()

