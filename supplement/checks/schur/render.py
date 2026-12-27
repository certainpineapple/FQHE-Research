"""Compile the chapter sources with the local Jain 3/7 proof template and offline KaTeX."""
from html import escape
from html.parser import HTMLParser
import json, re, subprocess, sys
from pathlib import Path
here=Path(__file__).resolve().parent
project=Path(sys.argv[1]) if len(sys.argv)>1 else Path.home()/'Documents'/'Codex'/'2026-12-19'/'jack'
frozen=(here/'proof_style.inc').read_text('utf8')
license_html,style=frozen.split('<style>',1)
mathcss=style.split('</style>',1)[0]
assert all('data:' in u for u in re.findall(r'url\((.*?)\)',mathcss))
css=''
css+=r"""
html{scroll-padding-top:28px}main{max-width:1050px;padding-top:44px}
article{border-top-width:2px;margin-top:44px;padding-top:28px}
article h1{font-size:31px}article h2{margin-top:35px}
body{font-size:17px;letter-spacing:.008em;line-height:1.94}
.summary{grid-template-columns:158px 1fr;padding:22px 25px}
#overview h1{font-size:38px;line-height:1.35;margin-bottom:22px}
.summary a{font-weight:600;text-decoration:none}
section#contents{border-top:1px solid #99b7b2;margin-top:36px}
article p{text-align:justify}p a[href^="#"]{text-decoration-color:#9cbab4}
.katex{letter-spacing:0}.katex-display{margin:.6em auto}
.eq{padding:0 4px}.formula>.katex-display{min-width:0;width:max-content}
#progress{position:fixed;left:0;top:0;right:0;height:4px;z-index:6}
#progress i{display:block;height:100%;background:#16827b}
#up{position:fixed;bottom:24px;right:18px;padding:5px 12px;color:#125f5e;background:#edf4ef;border:1px solid #bad0ca;font-size:14px;text-decoration:none}
.sub:hover{color:#006461}
.sidenote{font-size:15px;color:#38525c;border-left:3px solid #a2c2b9;padding-left:14px}
table th, table td{font-size:16px}table td{font-variant-numeric:tabular-nums}
@media print{main{padding:0}nav,.quick,header a,#progress,#up{display:none}table,.eq{break-inside:avoid}h2,h3{break-after:avoid}body{font-size:10.3pt;background:white}.scroll,.formula{overflow:visible}table,td,th{font-size:9pt}article{break-before:page}}
"""
content=[
 ('model','模型与核'),('charge','带电扇区'),('plane','平面低体项'),
 ('spectrum','全谱分簇'),('tails','五体与六体'),('all_sizes','全部更高体数'),
 ('growth','体数增长'),('sphere','球面分离极限'),('closed_shell','固定填充下界'),
 ('locality','空间局域性'),('norm','全空间的最优误差'),('checks','证书和范围')]
title='三层 Jain 态的静态 Schur 补与局域性'
intro="""<div id="overview"><div class="kicker">正向 3/7　 /　计算机辅助证明稿　 /　2026.12.26</div>
<h1>三层 Jain 态的静态 Schur 补与局域性</h1>
<p>从三条简并电子朗道能级上的二体正交投影出发，固定全体电子位于最低朗道能级的振幅，求完整能量的最小值。这个操作保留了哪些复合费米子态，又在相隔很远的电子簇之间留下了什么？</p>
<div class="summary">
<span><a href="#sec3">零模与带电扇区</a></span><p>核恰为前三条 Λ 能级的普通投影像。单空穴只保留三支多重态。对所有闭壳，加一个磁通时三个空穴的全部构型均保留，减一个磁通时核为零。</p>
<span><a href="#sec13">不可约多体项</a></span><p>四体只罚相对次数 6。五体有严格非零的指数尾。六体起每个固定体数的谱宽都不衰减。以裸 V<sub>1</sub> = 1 计，六体谱宽趋于 0.07565627697486…。</p>
<span><a href="#sec24">实际闭壳序列</a></span><p>即使每个尺寸都重选相互作用，精确表示整个静态补所需的体数仍随人数线性增长。高磁量子数扇区上的最优逼近误差有双侧指数界。</p>
<span><a href="#sec29">空间局域性</a></span><p>相隔宏观距离的两条纬带有非零的混合能量差。在高磁量子数扇区，两个赤道远隔探针的混合响应范数与 1/F² 同阶。</p>
<span><a href="#sec33">全空间最优误差</a></span><p>对整个闭壳 LLL，固定体数上限至少为 2 时，最优误差与人数同阶。首阶等于消元修正范数的一半，在裸二体项上加常数即可达到。</p></div>
<p class="note">第 19 节把体数增长与角动量增长分开。第 23 节和第 24 节分别处理稀疏球面与固定填充。全文未论证体能隙，研究稿尚待独立同行复核。</p></div>"""
eqs=set()
formulas=[]
secids=[]
def expr(s,d=False):
    i=len(formulas)
    formulas.append((s.strip(),d))
    return '@@M'+str(i)+'@@'
def display(m):
    s=m[1].strip()
    tag=re.search(r'\\tag\{([0-9]+)\}',s)
    suff='>'
    if tag:
        s=s[:tag.start()]+s[tag.end():]
        k=int(tag[1])
        assert k not in eqs
        eqs.add(k)
        suff=f' id="eq{k}"><a class="tag" href="#eq{k}">({k})</a>'
    return '\n\n<div class="eq"'+suff+'<div class="formula">'+expr(s,True)+'</div></div>\n\n'
def fmt(s):
    t=escape(s.strip())
    t=re.sub(r'\*\*(.*?)\*\*',r'<strong>\1</strong>',t)
    t=re.sub(r'\[([^\]]+)\]\((https://[^)]+)\)',r'<a href="\2" rel="noopener">\1</a>',t)
    t=re.sub(r'第 (\d+) 节',r'<a href="#sec\1">第 \1 节</a>',t)
    t=re.sub(r'(式 |至 |、|与 |和 |由 )\((\d+)\)',r'\1<a href="#eq\2">(\2)</a>',t)
    return t
def para(b,links):
    if b.startswith('<div class="eq"'):return b
    if b.startswith('#'):
        lvl=len(b)-len(b.lstrip('#'))
        head=fmt(b[lvl+1:])
        attr=''
        if lvl==2:
            j=int(re.match(r'(\d+)',head)[1])
            links.append(f'<a class="sub" href="#sec{j}">{head}</a>')
            secids.append(j)
            attr=f' id="sec{j}"'
        return f'<h{lvl}{attr}>{head}</h{lvl}>'
    if b.startswith('    '):
        return '<pre>'+escape('\n'.join(l[4:]for l in b.splitlines()))+'</pre>'
    if b.startswith('|'):
        body=[]
        for i,line in enumerate(b.splitlines()):
            if i==1:continue
            cells=line.strip().strip('|').split('|')
            if i==0: count=len(cells)
            assert len(cells)==count,(b,i)
            tag='th' if i==0 else 'td'
            body.append('<tr>'+''.join(f'<{tag}>{fmt(x)}</{tag}>' for x in cells)+'</tr>')
        return '<div class="scroll"><table>'+''.join(body)+'</table></div>'
    if b.startswith('* '):return '<p class="dot"><b>•</b>'+fmt(b[2:])+'</p>'
    return '<p>'+fmt(b)+'</p>'
body=[]
toc=[]
for i,(name,heading) in enumerate(content,1):
    md=(here/(name+'.md')).read_text('utf-8-sig')
    md=re.sub(r'\\\[(.*?)\\\]',display,md,flags=re.S)
    md=re.sub(r'\\\((.*?)\\\)',lambda m:expr(m[1]),md,flags=re.S)
    links=[]
    text='\n'.join(para(p.rstrip(),links)for p in re.split(r'\n\s*\n',md) if p.strip())
    body.append(f'<article id="{name}"><header>{i:02}　/　{heading}<a href="#contents">目录 ↑</a></header>\n'+text+'</article>')
    toc.append(f'<aside><a href="#{name}">{i:02}　{heading}</a>'+''.join(links)+'</aside>')
assert secids==list(range(1,39)),secids
assert eqs==set(range(1,107)),eqs
toc='<section id="contents"><nav>'+''.join(toc)+'</nav></section>'
lib=here/'node_modules'/'katex'/'dist'/'katex.min.js'
if not lib.is_file(): lib=project/'tmp'/'audit_render_lib'/'katex'/'katex.min.js'
if not lib.is_file(): lib=project.parents[1]/'2026-12-17'/'jack'/'work'/'katex.cjs'
if not lib.is_file(): raise FileNotFoundError('To re-render, install katex@0.16.22 locally.')
js="""const K=require(process.argv[1]),fs=require('node:fs');
const vals=JSON.parse(fs.readFileSync(0,'utf8')).map(([s,d],i)=>{
 try{return K.renderToString(s,{displayMode:d,strict:'ignore',throwOnError:true,trust:false})}
 catch(e){console.error(i,s,e.message);process.exit(1)}});
process.stdout.write(JSON.stringify(vals));"""
p=subprocess.run(['node','-e',js,str(lib)],input=json.dumps(formulas).encode(),capture_output=True,cwd=here)
if p.returncode: raise RuntimeError(p.stderr.decode('utf8')[-1200:])
tex=json.loads(p.stdout)
out=re.sub(r'@@M(\d+)@@',lambda m:tex[int(m[1])],intro+toc+'\n'.join(body))
assert not any(x in out for x in ('katex-error','@@M',r'\(',r'\['))
script="""<script>
function progress(){let h=document.documentElement;document.querySelector('#progress i').style.width=(100*h.scrollTop/Math.max(h.scrollHeight-h.clientHeight,1))+'%'}
function fit(){document.querySelectorAll('.formula').forEach(f=>{f.style.fontSize='';let k=f.firstElementChild,r=f.clientWidth/k.getBoundingClientRect().width;if(r<1)f.style.fontSize=Math.max(.75,r*.99)+'em'});progress()}
document.fonts.ready.then(fit);addEventListener('resize',fit);addEventListener('scroll',progress,{passive:true});addEventListener('beforeprint',fit);addEventListener('afterprint',fit)
</script>"""
html='<!doctype html><html lang="zh-CN"><head><meta charset="utf-8"><title>'+title+'</title>'+license_html+'<style>'+mathcss+css+'</style></head><body><div id="progress"><i></i></div><main>'+out+'</main><a id="up" href="#contents">目录 ↑</a>'+script+'</body></html>'
class Check(HTMLParser):
    def __init__(self):
        super().__init__()
        self.anchors=set()
        self.targets=set()
    def handle_starttag(self,tag,a):
        kv=dict(a)
        assert tag not in ('link','img','iframe')
        assert not (tag=='script' and 'src' in kv)
        if 'id' in kv:
            assert kv['id'] not in self.anchors
            self.anchors.add(kv['id'])
        href=kv.get('href','')
        if href.startswith('#'): self.targets.add(href[1:])
        elif href: assert href.startswith('https://arxiv.org/')
c=Check()
c.feed(html)
c.close()
assert not c.targets-c.anchors,c.targets-c.anchors
(here/'Jain37_Schur.html').write_text(html,'utf8')
print('articles',len(content),'sections',len(secids),'formulas',len(tex),'numbered',len(eqs),'anchors',len(c.targets),'bytes',len(html.encode('utf8')))
