"""Build the bilingual papers from this collection's Markdown subset with XeLaTeX."""
import re, subprocess, tempfile
from pathlib import Path
base=Path(__file__).resolve().parents[1]
header=r"""\documentclass[11pt,a4paper]{ctexart}
\usepackage{amsmath,amssymb,mathrsfs,booktabs,graphicx,xcolor,geometry,fancyhdr,hyperref}
\geometry{left=23mm,right=23mm,top=24mm,bottom=25mm,headheight=16pt}
\definecolor{sea}{HTML}{00675F}
\definecolor{navy}{HTML}{19334E}
\hypersetup{colorlinks=true,linkcolor=sea,urlcolor=sea,pdfauthor={}}
\pagestyle{fancy}\fancyhf{}\fancyhead[L]{\small\color{navy}FQHE Research}\fancyhead[R]{\small\color{sea}\nouppercase{\leftmark}}\fancyfoot[C]{\thepage}
\setlength{\parindent}{0pt}\setlength{\parskip}{.45em}\setlength{\emergencystretch}{3em}
\newsavebox{\myeq}
\newcommand{\fit}[1]{\sbox{\myeq}{#1}\ifdim\wd\myeq>\linewidth\resizebox{\linewidth}{!}{\usebox{\myeq}}\else\usebox{\myeq}\fi}
\begin{document}
"""
def fmt(x):
 def text(t):
  t=re.sub(r'([%&_#])',r'\\\1',t)
  t=t.replace('−','-').replace('→',r'$\to$').replace('Λ',r'$\Lambda$').replace('×',r'$\times$').replace('≥',r'$\ge$').replace('≤',r'$\le$')
  return t.replace('Δ',r'$\Delta$').replace('′',r"$^{\prime}$").replace('⁺',r'$^+$').replace('†',r'$^\dagger$').replace('₁',r'$_1$').replace('−','-')
 x=re.sub(r'\[([^\]]+)\]\(([^)]+)\)',lambda m:m[1] if not m[2].startswith('http') else r'\href{'+m[2]+'}{'+m[1]+'}',x)
 x=''.join(v if i%2 else text(v) for i,v in enumerate(x.split('$')) for v in (['$'+v+'$'] if i%2 else [v]))
 return re.sub(r'\*\*(.*?)\*\*',r'\\textbf{\1}',x)
def normalize(s):
 s=s.replace(r'\lt ', '<').replace(r'\gt ', '>').replace('\\{}\n','\\\n')
 # Read GitHub math spans and fenced equations in the local PDF renderer.
 return re.sub(r'(?m)^```(?:math)?$', '$$',s).replace('$`','$').replace('`$','$')
def render(p):
 s=normalize(p.read_text(encoding='utf8')).splitlines()
 out=[header,r'\setlength{\parskip}{.28em}',r'\hypersetup{pdftitle={'+fmt(s[0][2:])+'}}',r'{\color{sea}\large FQHE Research \quad / \quad '+p.stem[:2]+r'}\par\bigskip',r'{\LARGE\bfseries\color{navy}'+fmt(s[0][2:])+r'}\par',r'{\large\color{sea}'+fmt(s[2].strip('*'))+r'}\par\medskip']
 out.extend(front(p))
 i=6
 while i<len(s):
  line=s[i].strip();i+=1
  if not line or line.startswith('[↑'):continue
  if line=='$$':
   j=s.index('$$',i);q=' '.join(s[i:j]);i=j+1
   q=re.sub(r'\\tag\{(.*?)\}',r'\\qquad (\1)',q).replace('\u200c','')
   out.append(r'\par\smallskip{\centering\fit{$\displaystyle '+q+r'$}\par}\smallskip')
  elif line.startswith('|'):
   rows=[line]
   while i<len(s) and s[i].startswith('|'):rows.append(s[i]);i+=1
   out.append(r'\par{\centering\fit{\begin{tabular}{'+'l'*(line.count('|')-1)+r'}\toprule')
   for idx,row in enumerate(rows):
    out.append(r'\midrule' if idx==1 else ' & '.join(fmt(x.strip()) for x in row[1:-1].split('|'))+r'\\')
   out.append(r'\bottomrule\end{tabular}}\par}')
  elif line.startswith('## '):
   name=line[3:]
   if name.isascii() and ' ' not in name:
    i+=1;title=s[i].strip('*');i+=1
   else:title=name;name='Credits'
   out.append(r'\section*{\color{navy}'+fmt(title)+r'}\markboth{'+fmt(name)+r'}{}\pdfbookmark[1]{'+fmt(title)+'}{s'+str(i)+'}')
  elif line.startswith('#'):out.append((r'\subsection*{\large\color{sea}' if line.startswith('### ') else r'\subsubsection*{\normalsize\color{navy}')+fmt(line.lstrip('# '))+'}')
  else:out.append(fmt(line)+r'\par')
 return '\n'.join(out)+'\n'+r'\end{document}'
def build(p):
 with tempfile.TemporaryDirectory() as tmp:
  t=Path(tmp);(t/'paper.tex').write_text(render(p),encoding='utf8')
  for _ in range(2):
   r=subprocess.run(['xelatex','-no-shell-escape','-halt-on-error','-interaction=nonstopmode','paper.tex'],cwd=t,stdout=subprocess.PIPE)
   if r.returncode:raise RuntimeError(r.stdout.decode('utf8','replace')[-700:])
  warnings=[x for x in (t/'paper.log').read_text(encoding='utf8',errors='replace').splitlines() if 'Missing character' in x or 'Overfull' in x]
  print(p.stem,len(warnings),warnings[:5])
  (base/'pdf').mkdir(exist_ok=True)
  (base/'pdf'/(p.name[:-6]+'.pdf')).write_bytes((t/'paper.pdf').read_bytes())

credit='prepared by Xiang-Jian Hou with advice from Ying-Hai Wu'
names=['01-jain','02-charged','03-schur']
rows=(base/'checks/results.txt').read_text('utf8').splitlines()
results={k:(anchor,[zh,en],rows[j+1:j+3]) for j in range(0,len(rows),3)
         for k,anchor,zh,en in [rows[j].split('|')]}
def ids(i):
 return [k for k in results if k[0] in ('A','BC','D')[i]]
def front(p):
 i=names.index(p.name.split('.')[0]);en=int('.en.' in p.name)
 lines=[r'{\footnotesize '+credit+r'}\par\medskip',
        r'{\color{sea}\bfseries '+['主要结论','Results'][en]+r'}\par',
        r'\begingroup\normalsize\setlength{\parskip}{.52em}']
 if i==1:lines.append([r'取费米 $2/5$ 闭壳，$N=2n$，$F_0=5n-4$。$C(a,b)=\binom ab$。',
                       r'Fermionic $2/5$ closed shell with $N=2n$, $F_0=5n-4$. Write $C(a,b)=\binom ab$.'][en]+r'\par')
 for k in ids(i):
  a,title,body=results[k]
  lines.append(r'\textbf{\color{navy}'+k+r'\quad '+fmt(title[en])+r'}\quad '+math_summary(body[en])+r'\par')
 lines.append(r'\endgroup')
 if i==0:
  lines+= [r'\medskip{\color{sea}\bfseries '+['相互作用','Interaction'][en]+r'}\par',
    [r'所有耦合均为正。对每个子集排斥低于以下阈值的完整通道，再在六体 $m=15p+3$ 处排斥由 $\ell_p$ 的对偶向量生成的一个多重态。',
     r'Use positive couplings on every subset. Exclude all channels below the following thresholds, then exclude one multiplet generated by the dual of $\ell_p$ at six-body $m=15p+3$.'][en],
    r'\[(c_2,c_3,c_4,c_5)=(p-1,3p-1,6p,10p+1),\]',
    r'\[\ell_p=(3p+1)^2a_{11}+(9p^3+43p^2+19p+1)a_{01}-4(p-1)^2(2p+1)a_{00}.\]',
    [r'式 (16) 定义标号单项式系数。费米 $2/5$ 只需在 $m=33$ 施加 $49a_{11}+283a_{01}-20a_{00}=0$。完整算符见式 (12)、(24)。',
     r'Equation (16) defines the labeled coefficients. For fermionic $2/5$ the extra condition is $49a_{11}+283a_{01}-20a_{00}=0$ at $m=33$. See Eqs. (12) and (24) for the operator.'][en]]
 if i==2:
  lines+= [r'\medskip{\color{sea}\bfseries '+['两种母模型的单空穴计数','Single-hole counts for the two parents'][en]+r'}\par',
   [r'取 $N=2n+1,\ F=5n-1,\ n\ge4$。第一篇的局域模型比整体静态消元多出一条 $L=(n-3)/2$ 的多重态，维数恰为 $n-2$。见第二篇 B01、B03。',
    r'At $N=2n+1,\ F=5n-1,\ n\ge4$, the local model of Paper I has one more multiplet than global static elimination. Its spin is $(n-3)/2$ and its dimension is $n-2$. See B01 and B03 in Paper II.'][en]]
 lines+= [r'\par\vfill{\footnotesize '+['研究稿，供复核。ChatGPT 参与推导与写作。','Working paper for review. ChatGPT contributed to the derivations and writing.'][en]+r'}\clearpage',
  r'\setlength{\parskip}{.4em}']
 return lines


def math_summary(s):
 forms=['N = 2n ≥ 4','p ≥ 1','F = p(N−1)+n−2','floor((N+2)/4)','p−q',
        'N ≥ 6','2f′(0)+nf(0) = 0','f(3+1/p) = 0','d−1','p = 2','n ≥ 3',
        '2 × 2','m ≥ 0','N ≥ m+4','C(n+d+1,2d)','1 ≤ d ≤ n+1','C(n+3−d,2d)',
        'n ≥ 3d','d ≥ 1','N = 2n+1','F = 5n−1','n ≥ 4','3n','L = (n+1)/2',
        '(n−1)/2','(n−3)/2','F = 5n−2','(n−1,n+1,1)','L = (n+2)/2','n+3',
        'N = 2n ≥ 8','F = 5n−3','L = n−2','n−3','4n−8','C(2n+2,2)+4n−8',
        'C(n+2,2)','S = A − B D⁺ B†','D⁺','ker S = P(ker H)','2n+2','V₁ = 1','m ≥ 200']
 def math(m):
  x=m[0].replace('−','-').replace('≥',r'\ge ').replace('≤',r'\le ').replace('×',r'\times ').replace('′',"'").replace('⁺','^+').replace('†',r'^\dagger').replace('₁','_1').replace('ker',r'\ker').replace('floor((N+2)/4)',r'\lfloor (N+2)/4\rfloor')
  return '$'+re.sub(r'C\(([^,]+),([^)]+)\)',r'\\binom{\1}{\2}',x)+'$'
 return fmt(re.sub('|'.join(map(re.escape,sorted(forms,key=len,reverse=True))),math,s))

import pymupdf as pdf
from PIL import Image

def edition(en):
 lang=['zh','en'][en]
 guide=pdf.open()
 volume=pdf.open()
 toc=[]; targets=[]; books=[]
 for i,name in enumerate(names):
  stem=name+('.en' if en else '')
  f=base/'pdf'/(stem+'.pdf')
  d=pdf.open(f)
  src=(base/'source'/(stem+'.md.in')).read_text('utf8')
  title=src.splitlines()[0][2:]
  anchors=re.findall(r'^## (\w+)$',src,re.M)
  chapters=d.get_toc()
  assert len(anchors)==len(chapters)-1
  chapter={a:n for a,(_,t,n) in zip(anchors,chapters)}
  assert min(chapter.values())==2
  guide.insert_pdf(d,from_page=0,to_page=0)
  books.append((d,stem,title,chapter,chapters))
  toc.append([1,title,i+1])
 guide.set_toc(toc)
 guide.set_metadata({'title':'FQHE Research · '+['成果导读','Reading guide'][en]})
 guide.save(base/'pdf'/('overview-'+lang+'.pdf'),garbage=4,deflate=True)
 volume.insert_pdf(guide)
 contents=[[1,['导读与目录','Guide and contents'][en],1]]+[[2,t,n] for _,t,n in toc]
 for i,(d,stem,title,chapter,chapters) in enumerate(books):
  offset=len(volume)-1
  volume.insert_pdf(d,from_page=1)
  contents.append([1,title,offset+2])
  contents.extend([[2,t,offset+n] for _,t,n in chapters])
  for k in ids(i):
   p=chapter[results[k][0]]
   for doc,idx,dest in [(d,0,p-1),(volume,i,p-1+offset)]:
    page=doc[idx]
    r=page.search_for(k)[0]
    assert r.x0<80
    page.insert_link({'kind':pdf.LINK_GOTO,'from':pdf.Rect(64,r.y0-1,530,r.y1+1),'page':dest,'to':pdf.Point(0,0)})
  for j in range(offset+1,len(volume)):
   volume[j].insert_link({'kind':pdf.LINK_GOTO,'from':pdf.Rect(60,27,165,61),'page':i,'to':pdf.Point(0,0)})
  d.set_metadata({'title':title})
  raw=d.tobytes(garbage=4,deflate=True)
  web(i,en,stem,title,d,chapter,chapters)
  d.close()
  (base/'pdf'/(stem+'.pdf')).write_bytes(raw)
 volume.set_toc(contents)
 volume.set_metadata({'title':'FQHE Research · '+['中文合订本','Collected papers'][en]})
 volume.save(base/'pdf'/('FQHE-'+lang+'.pdf'),garbage=4,deflate=True)

def web(i,en,stem,title,d,chapter,chapters):
 alt=names[i]+('' if en else '.en')
 nav=f"[Overview](../README.md) · [{'中文' if en else 'English'}]({alt}.md) · [PDF](../pdf/{stem}.pdf) · [Source](../source/{stem}.md.in)"
 parts=['# '+title,nav,credit,['点击编号跳至推导。正文按 PDF 原页显示，检索和复制可用 PDF 或排版源文件。','Select a result to jump to its proof. The pages below reproduce the typeset paper. Use the PDF or source to search and copy text.'][en]]
 if i==1:parts.append(['从费米 2/5 闭壳出发，N = 2n，F₀ = 5n−4。C(a,b) 表示二项式系数。','Start at the fermionic 2/5 closed shell with N = 2n and F₀ = 5n−4. C(a,b) denotes a binomial coefficient.'][en])
 for k in ids(i):
  a,t,b=results[k]
  parts.append(f"**[{k} · {t[en]}](#{a.lower()})**\n\n{b[en]}")
 if i==0:
  parts.extend([['**六体条件**　对每个子集，分别排斥低于 (p−1, 3p−1, 6p, 10p+1) 的二至五体通道。在六体 m = 15p+3 处只排斥一个多重态。以下等式使用式 (16) 定义的标号单项式系数。','**Six-body condition**  Exclude every channel below the two- through five-body thresholds (p−1, 3p−1, 6p, 10p+1), respectively. At six-body m = 15p+3 exclude a single multiplet. The labeled coefficients in the condition below are defined in Eq. (16).'][en],
  '> (3p+1)² a₁₁ + (9p³+43p²+19p+1) a₀₁ − 4(p−1)²(2p+1) a₀₀ = 0',
  '[2/5 · m = 33](#functional)　49 a₁₁ + 283 a₀₁ − 20 a₀₀ = 0'])
 parts.append(' · '.join(f'[{a}](#{a.lower()})' for a in chapter))
 dest=base/'pages'/stem
 dest.mkdir(exist_ok=True,parents=True)
 for j in range(2,len(d)+1):
  for (a,n),(_,t,_) in zip(chapter.items(),chapters):
   if j==n:parts.extend(['## '+a,'**'+t+'**'])
  pix=d[j-1].get_pixmap(matrix=pdf.Matrix(2.4,2.4),colorspace=pdf.csGRAY)
  im=Image.frombytes('L',(pix.width,pix.height),pix.samples)
  fn=f'{j:02}.png'
  im.quantize(colors=32,dither=Image.Dither.NONE).save(dest/fn,optimize=True)
  label=('Page ' if en else '第 ')+str(j)+('' if en else ' 页')
  parts.append(f'![{label}](../pages/{stem}/{fn})')
  if j%4==0:parts.append(nav)
 parts.append(nav)
 (base/'papers'/(stem+'.md')).write_text('\n\n'.join(parts)+'\n','utf8')

def overview():
 parts=['# FQHE Research · 分数量子霍尔研究',credit,
 '**Three papers in English and Chinese** · [Reading guide](pdf/overview-en.pdf) · [Collected papers](pdf/FQHE-en.pdf) · [Sources](CITATIONS.md) · [Checks](VERIFICATION.md)',
 '**三篇中英文研究稿** · [三页导读](pdf/overview-zh.pdf) · [中文合订本](pdf/FQHE-zh.pdf) · [文献与范围](CITATIONS.md) · [复算与编译](VERIFICATION.md)',
 '## Overview',
 '**At filling 2/(2p+1), one six-body multiplet selects the fully projected Jain state.** The lower clustering constraints alone leave floor((N+2)/4) singlets. At 2/5 the local parent and static elimination agree at closure but give **3n and 2n+2** single-hole zero modes, respectively, for 2n+1 electrons with n ≥ 4.',
 '**在 2/(2p+1) 序列上，增加一个六体多重态的排斥，便能从 floor((N+2)/4) 个候选单态中唯一选出完全投影 Jain 态。** 在 2/5，两种母模型有相同的闭壳零模。到了 2n+1 个电子的单空穴扇区，局域模型有 **3n** 个零模，静态消元有 **2n+2** 个，差一套 L = (n−3)/2 的多重态，n ≥ 4。']
 links=['| Paper | English PDF | 中文 PDF | Online · 在线阅读 |','|---|---|---|---|']
 for i,name in enumerate(names):
  zh,en=[(base/'source'/(name+ext+'.md.in')).read_text('utf8').splitlines()[0][2:] for ext in ('','.en')]
  links.append(f"| {'I'*(i+1)} | [{en}](pdf/{name}.en.pdf) | [{zh}](pdf/{name}.pdf) | [English](papers/{name}.en.md) · [中文](papers/{name}.md) |")
 parts+=['\n'.join(links),'[Human and AI contributions · 贡献说明](AI_CONTRIBUTIONS.md) — ChatGPT contributed to the derivations and writing. These working papers are open for review. 本辑为供复核的研究稿，ChatGPT 参与了推导与写作。','## Results',
 'Each result links to the proof in both languages. C(a,b) denotes a binomial coefficient. The first three pages of each collected PDF form a clickable index. 下面每项均可跳至中英文推导。C(a,b) 表示二项式系数。合订本前三页可点击跳转。']
 for i,name in enumerate(names):
  parts.append(['### I · Closed shells · 闭壳层','### II · Charged sectors at 2/5 · 带电扇区','### III · Static elimination · 静态消元'][i])
  if i==0:parts.append('**[Interaction · 相互作用](papers/01-jain.md#functional)**　[English](papers/01-jain.en.md#functional)\n\nFor k = 2, 3, 4, 5 exclude m below (p−1, 3p−1, 6p, 10p+1), respectively. At k = 6 impose the following condition at m = 15p+3 with Eq. (16) defining the coefficients. 二至五体排斥上述阈值以下的所有通道。六体只在 m = 15p+3 施加下式，系数定义见式 (16)。\n\n> (3p+1)² a₁₁ + (9p³+43p²+19p+1) a₀₁ − 4(p−1)²(2p+1) a₀₀ = 0')
  if i==1:parts.append('Closed shell · 闭壳层　N = 2n, F₀ = 5n−4.　**B03** gives an exact count. **C01** gives a lower bound. B03 为精确计数，C01 为下界。')
  table=['| ID | English | 中文 |','|---|---|---|']
  for k in ids(i):
   a,t,b=results[k]
   table.append(f'| {k} | [**{t[1]}**](papers/{name}.en.md#{a.lower()}) · {b[1]} | [**{t[0]}**](papers/{name}.md#{a.lower()}) · {b[0]} |')
  parts.append('\n'.join(table))
 (base/'README.md').write_text('\n\n'.join(parts)+'\n','utf8')

if __name__=='__main__':
 for p in sorted((base/'source').glob('*.md.in')):build(p)
 for en in (0,1):edition(en)
 overview()
