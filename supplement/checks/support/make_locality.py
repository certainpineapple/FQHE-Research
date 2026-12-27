"""Build the linked, offline Chinese proof from the local manuscripts."""
from pathlib import Path
from html import escape
from html.parser import HTMLParser
import json, os, re, subprocess, sys

HERE = Path(__file__).resolve().parent
ASSETS = HERE / 'assets'
OSRC = Path(os.environ.get('JAIN_HTML',ASSETS/'formula.html'))
NODE = Path(os.environ.get('JAIN_KATEX',ASSETS/'katex.cjs'))
if not __debug__:
    raise SystemExit('Keep Python assertions enabled.')
SOURCES = [
    ('locality_readme','guide','总览','单洞结论与适用条件'),
    ('top_holes','top','第一篇','最高层洞的共同支撑'),
    ('charged_locality','all','第二篇','全部普通支和额外零模'),
    ('linear_cap','cap','第三篇','线性磁通界'),
    ('central_hole','pure','第四篇','单个投影纯态'),
    ('occupations','occ','第五篇','指定每层占据数'),
    ('max_spin','spin','第六篇','多洞的最大总自旋'),
    ('uniform_insertion','extra','第七篇','多洞超额的显式起点'),
    ('rational_rows','poles','第八篇','有理行的独立下界'),
    ('every_spin','every','第九篇','单洞任意完整多重态'),
    ('filtered_spin','sharp','第十篇','统一的单洞尺寸界'),
    ('distinct_rays','rays','第十一篇','不同位置的相干洞叠加'),
    ('coherent_cut','cut','第十二篇','电子投影后的支撑门槛'),
    ('pinning','pin','第十三篇','单点相干洞的精确模型'),
    ('ray_linear','linear','第十四篇','固定叠加态的线性下界'),
    ('multi_pin','multi','第十五篇','多点张成空间的精确模型'),
    ('confluent_holes','jets','第十六篇','重合点与高阶取值'),
    ('marked_power','mark','第十七篇','不同点的统一尺寸界'),
    ('derivative_pin','deriv','第十八篇','一阶导数洞的十体构造'),
    ('jet_order','order','第十九篇','任意纯态的最小体数阶'),
    ('jet_subspace','spaces','第二十篇','指定子空间的最小体数阶'),
    ('direct_groups','fast','第二十一篇','直接读取外侧电子'),
    ('colored_power','color','第二十二篇','分色二元式与非对称 Jack 核'),
    ('mixed_cut','mixed','第二十三篇','单洞及多洞的加强界'),
    ('fixed_divisor','fixed','第二十四篇','指定位置的精确切片'),
    ('short_pin','short','第二十五篇','三人联合读数的精确模型'),
    ('central_groups','cg','第二十六篇','中间轨道与部分固定的洞'),
    ('apolar_cut','apolar','第二十七篇','单洞投影前的充要条件'),
    ('two_slots','slots','第二十八篇','重根层的齐次延拓'),
    ('linear_apolar','lcat','第二十九篇','单洞纯态的线性尺寸界'),
    ('invariant_top','itop','第三十篇','最高层任意多洞多重态'),
    ('mixed_spin','mspin','第三十一篇','跨层多重态及三人反例'),
    ('joint_order','joint','第三十二篇','精确选出单洞整支的体数上界'),
    ('second_rows','srows','第三十三篇','只读二阶行的精确选择'),
    ('second_global','sglobal','第三十四篇','二阶行数与多洞十体核'),
    ('grid_lift','sgrid','第三十五篇','三次重复取值的投影单射'),
    ('exterior_glue','eglue','第三十六篇','大切片拼回普通三层态'),
    ('lifted_spaces','lspace','第三十七篇','最低层填满的任意子空间'),
    ('last_cut','last','第三十八篇','三洞与最后一人的切片'),
    ('six_rows','sixr','第三十九篇','半数电子与秩一联合读数'),
    ('residue_groups','rgroups','第四十篇','单洞所有多重态的尺寸界'),
    ('binary_span','binary','附录','二元式幂定理的证明'),
    ('locality_bridge','bridge','核查一','旧两人步骤的替代证明'),
    ('locality_checks','audit','核查二','证明和证书范围'),
]
LABELS = {a+'.md':b for a,b,_,_ in SOURCES}
FORMULAS, HEAD, TEXT, LINKS = [], [], [], []
math_src = OSRC.read_text('utf8')
lic = math_src[math_src.index('<!-- The MIT'):math_src.index('<style>')]
math_css = re.search(r'<style>(.*?)</style>',math_src,re.S)[1].split('section[data-unit=')[0]
assert all('data:' in z for z in re.findall(r'url\((.*?)\)', math_css))
assert len(lic) < 3000 and lic.strip().endswith('-->')
STYLES = r"""
:root{--bg:#fafbf8;--ink:#192f39;--dim:#577074;--line:#cfddd9;--sea:#00625b;--mint:#eaf5f1;--amber:#995026;color-scheme:light}
*{box-sizing:border-box}
html{scroll-padding-top:24px}
body{margin:0;background:var(--bg);color:var(--ink);font:17px/1.91 'Microsoft YaHei','PingFang SC','Segoe UI',sans-serif;overflow-wrap:anywhere}
.wrap{display:grid;grid-template-columns:228px minmax(0,910px);justify-content:center;align-items:start;gap:clamp(25px,5vw,76px);padding:0 38px 88px;max-width:1380px;margin:auto}
aside{position:sticky;top:0;max-height:100vh;overflow:auto;padding:36px 12px 32px 0;font-size:14px;line-height:1.62;scrollbar-width:thin}
.brand{font-weight:700;font-size:1.1rem;color:var(--ink);border-bottom:1px solid var(--line);padding-bottom:22px;margin-bottom:20px}
.brand b{display:block;font-family:Georgia,serif;font-size:2.3rem;line-height:1.25;color:var(--sea)}
a{color:var(--sea);text-decoration:none;border-bottom:1px solid #a8c8bf}
a:hover,a:focus-visible{color:var(--amber);border-color:currentColor}
aside a,.mobile a,.small a{display:block;border:none}
aside a b{font-weight:500;display:block;color:var(--dim);font-size:.76rem}
aside a.major{font-weight:bold;font-size:.96rem;margin-top:14px}
summary{cursor:pointer;color:var(--dim);font-size:.83rem;margin:.3rem 0}
aside .sec{margin:5px 2px;padding-left:9px;border-left:2px solid var(--line);font-size:.8rem}
.note{display:block;border-top:1px solid var(--line);padding-top:15px;margin-top:25px;color:var(--dim)}
.mobile{display:none}main{min-width:0}
article{padding-top:45px;border-top:1px solid var(--line);margin-top:36px}
article:first-of-type{border:0;margin-top:0}
.meta{font-size:.86rem;color:var(--sea);display:flex;align-items:center;justify-content:space-between;gap:18px;letter-spacing:.04em}
.meta a{font-size:.79rem;color:var(--dim)}
h1,h2,h3{line-height:1.5;text-wrap:pretty}
h1{font-size:1.83rem;margin:16px 0 24px;letter-spacing:.015em}
h2{font-size:1.35rem;color:#164d50;margin:44px 0 14px;border-bottom:1px solid var(--line);padding-bottom:10px}
h3{font-size:1.11rem;margin:28px 0 10px;color:#165651}
p{margin:15px 0}strong{color:#104e4b}
p.thm{padding:13px 19px;border-left:4px solid var(--sea);background:var(--mint);margin-top:22px;border-radius:0 7px 7px 0}
p.bullet{padding-left:25px;position:relative;margin:10px 0}.bullet>b{position:absolute;left:0;color:var(--sea)}
.eq{display:flex;align-items:center;gap:8px;padding:10px 0;margin:3px 0}
.eq .form{min-width:0;overflow-x:auto;overflow-y:hidden;flex:auto;padding:6px 3px}
.eq .tag{border:none;color:var(--dim);font-family:Georgia,serif;flex:none;font-size:.95em}
.eq .form>.katex-display{margin:0 auto;width:max-content;min-width:100%}
.katex{font-size:1.1em}
p>.katex,li>.katex,h1>.katex{display:inline-block;vertical-align:middle;max-width:100%;overflow-x:auto;overflow-y:hidden;padding:2px 0;line-height:1.4;scrollbar-width:thin}
.tables{overflow-x:auto;margin:20px 0}
table{margin:0 auto;min-width:100%;border-collapse:collapse;background:white;font-size:.93em;line-height:1.62}
th,td{padding:11px 12px;border-bottom:1px solid var(--line);text-align:left}th{background:var(--mint);color:#1b5250}
td .katex{white-space:nowrap}.tables.wide td,.tables.wide th{white-space:nowrap}
footer{border-top:1px dotted var(--line);padding:14px 0 0;text-align:right;font-size:.94rem;margin-top:26px}
:target{scroll-margin-top:12px}
.eq:target{background:#f5f3df}
@media(max-width:900px){html{scroll-padding-top:10px}.wrap{display:block;padding:0 24px 70px}aside{display:none}.mobile{display:block;padding:10px 0;border-bottom:1px solid var(--line)}.mobile summary{font-size:16px;font-weight:bold;color:var(--sea)}
.mobile a{margin:4px 0;font-size:.93rem}.mobile a span{display:inline-block;min-width:5em;color:var(--dim)}
article{padding-top:26px;margin-top:26px}.meta{letter-spacing:0}h1{font-size:1.58rem}h2{font-size:1.25rem;margin-top:34px}}
@media(max-width:580px){body{font-size:16px;line-height:1.84}.wrap{padding:0 16px 55px}
h1{font-size:1.42rem;line-height:1.46;margin:12px 0 20px}h2{font-size:1.18rem}h3{font-size:1.04rem}
th,td{padding:8px 10px;min-width:86px}.tables.wide td,.tables.wide th{min-width:35px}.katex{font-size:1.04em}
p.thm{padding:10px 13px}.eq{gap:4px;align-items:flex-start}.eq .tag{padding-top:3px;font-size:.82em}.eq .form{padding:8px 1px}
.meta{font-size:.78rem}}
@media print{body{font:10.8pt/1.65 'Microsoft YaHei',sans-serif;background:white}.wrap{display:block;padding:0}
aside,.mobile,footer,.meta a{display:none}article{break-before:page;border:0;padding:0}article:first-of-type{break-before:auto}
h1,h2,h3{break-after:avoid}a{border:0;color:inherit}.eq,tr{break-inside:avoid}.eq .form,p>.katex,.tables{overflow:visible}.eq{font-size:.83em}}
"""

def math(text,display):
    text=text.strip().replace(r'\begin{split}',r'\begin{aligned}').replace(r'\end{split}',r'\end{aligned}')
    FORMULAS.append((text,display))
    return '@!M'+str(len(FORMULAS)-1)+'!@'

def display(match):
    x = match[1]
    tag = re.search(r'\\tag\{([A-Za-z0-9.]+)\}',x)
    attrs,mark = '',''
    if tag:
        x = x[:tag.start()]+x[tag.end():]
        name = unit+'-eq-'+tag[1]
        attrs = f' id="{name}"'
        mark = f'<a class="tag" href="#{name}" aria-label="公式 {tag[1]}">({tag[1]})</a>'
    return f'\n\n<div class="eq"{attrs}><div class="form" tabindex="0">{math(x,True)}</div>{mark}</div>\n\n'

def link(match):
    caption,url = match[1],match[2]
    path,_,head = url.partition('#')
    if path in LABELS:
        url = '#'+LABELS[path]+('-'+head if head else '')
    elif not path.startswith(('http://','https://')):
        assert (HERE/path).is_file(), path
        LINKS.append(path)
    return f'<a href="{url}">{caption}</a>'

def prose(q):
    q=escape(q.strip()).replace('\n',' ')
    q=re.sub(r'\*\*(.+?)\*\*',r'<strong>\1</strong>',q)
    q=re.sub(r'`([^`]+)`',r'<code>\1</code>',q)
    q=re.sub(r'\[([^\[\]]+)\]\(([^)]+)\)',link,q)
    return q

def block(b):
    if b.startswith('<div class="eq"'):
        return b
    if b.startswith('|'):
        rows=[]
        for i,row in enumerate(b.splitlines()):
            if i==1:
                continue
            assert row.strip().endswith('|'),row
            cols = [prose(c) for c in row.strip()[1:-1].split('|')]
            if i==0:
                ncols=len(cols)
            assert len(cols)==ncols,(b,len(cols),ncols)
            tag='td' if i else 'th'
            rows.append('<tr>'+''.join(f'<{tag}>{c}</{tag}>' for c in cols)+'</tr>')
        cls='tables wide' if ncols>=6 else 'tables'
        return f'<div class="{cls}" tabindex="0"><table><thead>{rows[0]}</thead><tbody>'+''.join(rows[1:])+'</tbody></table></div>'
    if b.startswith('#'):
        assert '\n' not in b, b
        n=len(b)-len(b.lstrip('#'))
        t=prose(b[n+1:])
        attrs=''
        if n>1:
            sec=t.split('　')[0]
            assert re.fullmatch(r'[0-9]+(?:\.[0-9]+)?',sec),sec
            key=unit+'-'+sec
            attrs=f' id="{key}"'
            if n==2:
                HEAD[-1].append((key,t))
        return f'<h{n}{attrs}>{t}</h{n}>'
    out=[]
    for piece in re.split(r'\n(?=\* |\d+\. )',b):
        dot=re.match(r'^(\*|\d+\.) ',piece)
        if dot:
            num='•' if dot[1]=='*' else dot[1]
            out.append('<p class="bullet"><b>'+num+'</b>'+prose(piece[dot.end():])+'</p>')
        else:
            special=piece.startswith(('**定理','**命题','**单空穴','**不能。'))
            cls=' class="thm"' if special else ''
            out.append(f'<p{cls}>'+prose(piece)+'</p>')
    return '\n'.join(out)

for i,(f,unit,num,label) in enumerate(SOURCES):
    md=(HERE/(f+'.md')).read_text('utf-8-sig').strip()
    HEAD.append([])
    code=re.sub(r'\\\[(.*?)\\\]',display,md,flags=re.S)
    code=re.sub(r'\\\((.*?)\\\)',lambda m:math(m[1],False),code,flags=re.S)
    article=f'<article id="{unit}"><div class="meta"><span>{num}　·　球面正向 Jain 3/7</span><a href="#page">返回目录 ↑</a></div>'
    article+='\n'.join(block(b.strip()) for b in re.split(r'\n\s*\n',code) if b.strip())
    if i+1<len(SOURCES):
        nextunit=SOURCES[i+1]
        article+=f'<footer><a href="#{nextunit[1]}">下一篇　{nextunit[3]} →</a></footer>'
    TEXT.append(article+'</article>')
nav='<aside><div class="brand"><b>3⁄7</b>单洞支撑与局域性</div><nav aria-label="目录">'
mobile='<details class="mobile"><summary>单洞局域性　·　目录</summary>'
for (_,unit,num,title),sections in zip(SOURCES,HEAD):
    nav+=f'<a class="major" href="#{unit}"><b>{num}</b>{title}</a>'
    nav+='<details><summary>小节</summary>'+''.join(f'<a class="sec" href="#{dest}">{text}</a>' for dest,text in sections)+'</details>'
    mobile+=f'<a href="#{unit}"><span>{num}</span>{title}</a>'
nav+='</nav><span class="note">三层 CF · 最低朗道能级<br>带电扇区的正项零空间</span></aside>'
body=nav+'<main>'+mobile+'</details>'+'\n'.join(TEXT)+'</main>'
js="""const K=require(process.argv[1]),fs=require('node:fs');
let a=JSON.parse(fs.readFileSync(0,'utf8')).map(([t,d],i)=>{
 try{return K.renderToString(t,{displayMode:d,strict:'ignore',throwOnError:true,trust:false});}
 catch(e){console.error(i,t,e.message);process.exit(1)}});
process.stdout.write(JSON.stringify(a))"""
r=subprocess.run(['node','-e',js,str(NODE)],cwd=HERE,input=json.dumps(FORMULAS).encode(),capture_output=True)
if r.returncode:
    raise RuntimeError(r.stderr.decode('utf8')[-1500:])
math_array=json.loads(r.stdout)
for bad in (r'\(',r'\[','**','](','`'):
    assert bad not in body,body[max(0,body.find(bad)-65):body.find(bad)+80]
body=re.sub(r'@!M(\d+)!@',lambda m:math_array[int(m[1])],body)
assert not any(bad in body for bad in ('katex-error','@!M'))
page='<!doctype html><html lang="zh-Hans"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>三层 Jain 3/7 · 最高层单洞与低体正项</title>'+lic+'<style>'+math_css+STYLES+'</style></head><body id="page"><div class="wrap">'+body+'</div></body></html>'
class Audit(HTMLParser):
    ids=set()
    hrefs=[]
    math=0
    def handle_starttag(self,tag,attrs):
        a=dict(attrs)
        if 'id' in a:
            assert a['id'] not in self.ids,a['id']
            self.ids.add(a['id'])
        if tag=='a' and a['href'].startswith('#'):
            self.hrefs.append(a['href'][1:])
        if tag=='span' and a.get('class')=='katex':
            self.math+=1
        assert tag not in ('script','iframe','link')
check=Audit()
check.feed(page)
check.close()
assert not (set(check.hrefs)-check.ids),set(check.hrefs)-check.ids
assert check.math==len(FORMULAS)
out=HERE/'Jain37_locality.html'
if '--check' in sys.argv:
    assert out.read_bytes()==page.encode('utf8'), 'HTML has changed. Check the sources and KaTeX version.'
else:
    out.write_bytes(page.encode('utf8'))
print('files',len(SOURCES),'math',check.math,'anchors',len(check.ids),'internal links',len(check.hrefs),
      'local references',len(set(LINKS)),'size',out.stat().st_size)

