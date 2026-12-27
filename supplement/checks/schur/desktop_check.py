"""Headless local-file layout test only. No open user tabs or profiles are used."""
from pathlib import Path
from tempfile import TemporaryDirectory
from html import unescape
import subprocess, json, re
here=Path(__file__).resolve().parent
exe=next(p for p in [Path(r'C:\Program Files\Google\Chrome\Application\chrome.exe'),
                       Path(r'C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe')] if p.exists())
source=(here/'Jain37_Schur.html').read_text('utf8')
measure="""<script>
async function measureLocalPage(){
  await document.fonts.ready;fit();
  let arr=(s)=>Array.from(document.querySelectorAll(s));
  let o={
    w:innerWidth,doc:document.documentElement.scrollWidth,h:document.documentElement.scrollHeight,
    eq:arr('.eq').length,k:arr('.katex').length,sections:arr('h2').length,
    overflow:arr('.formula,pre,.scroll,article,p,nav,aside').filter(e=>e.scrollWidth>e.clientWidth+3)
      .map(e=>[e.parentElement.id,e.tagName,e.className,e.scrollWidth,e.clientWidth,e.innerText.slice(0,58)]),
    links:arr('a[href^="#"]').filter(a=>!document.getElementById(a.getAttribute('href').slice(1))).length,
    small:arr('.formula').filter(e=>parseFloat(getComputedStyle(e).fontSize)<14).map(e=>[e.parentElement.id,e.innerText.slice(0,45)]),
    loaded:document.fonts.status, fonts:Array.from(document.fonts).filter(f=>f.status==='error').length,
    texerrors:arr('.katex-error').length,
    heading:arr('h1,h2,h3').filter(e=>e.getBoundingClientRect().height>100).map(e=>e.innerText.slice(0,70))
  };
  document.body.innerHTML='<pre id="result"></pre>';document.querySelector('#result').textContent=JSON.stringify(o)
}
document.fonts.ready.then(measureLocalPage)
</script>"""
with TemporaryDirectory(prefix='local-layout-',dir=here,ignore_cleanup_errors=True) as root:
    assert Path(root).resolve().parent==here
    path=Path(root)/'proof-test.html'
    path.write_text(source.replace('</body>',measure+'</body>'),'utf8')
    for width,height in [(1280,900),(1600,1000)]:
        args=[str(exe),'--headless=new','--no-first-run','--no-default-browser-check',
              '--user-data-dir='+str(Path(root)/'profile'),f'--window-size={width},{height}',
              '--virtual-time-budget=12000','--dump-dom',path.as_uri()]
        out=subprocess.run(args,capture_output=True,timeout=180,creationflags=0x08000000)
        m=re.search(r'<pre id="result">(.*?)</pre>',out.stdout.decode('utf8','replace'),re.S)
        if not m:
            print('layout output status',out.returncode,'length',len(out.stdout))
            raise RuntimeError('No response from local test document')
        result=json.loads(unescape(m[1]))
        print(json.dumps(result,ensure_ascii=True),flush=True)
        assert result['k']>1400 and result['sections']==38
        assert not result['texerrors'] and not result['links'] and not result['fonts']
        assert not result['overflow'] and not result['heading'] and result['doc']<=width
