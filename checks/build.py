"""Build the Chinese papers from this collection's Markdown subset with XeLaTeX."""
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
  return t
 x=re.sub(r'\[([^\]]+)\]\(([^)]+)\)',lambda m:m[1] if not m[2].startswith('http') else r'\href{'+m[2]+'}{'+m[1]+'}',x)
 x=''.join(v if i%2 else text(v) for i,v in enumerate(x.split('$')) for v in (['$'+v+'$'] if i%2 else [v]))
 return re.sub(r'\*\*(.*?)\*\*',r'\\textbf{\1}',x)
def normalize(s):
 s=s.replace(r'\lt ', '<').replace(r'\gt ', '>').replace('\\{}\n','\\\n')
 # Read GitHub math spans and fenced equations in the local PDF renderer.
 return re.sub(r'(?m)^```(?:math)?$', '$$',s).replace('$`','$').replace('`$','$')
def render(p):
 s=normalize(p.read_text(encoding='utf8')).splitlines()
 out=[header,r'\hypersetup{pdftitle={'+fmt(s[0][2:])+'}}',r'{\color{sea}\large FQHE Research \quad / \quad '+p.stem[:2]+r'}\par\bigskip',r'{\LARGE\bfseries\color{navy}'+fmt(s[0][2:])+r'}\par',r'{\large\color{sea}'+fmt(s[2].strip('*'))+r'}\par\medskip']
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
   if name.isascii():
    i+=1;title=s[i].strip('*');i+=1
   else:title=name
   out.append(r'\section*{\color{navy}'+fmt(title)+r'}\markboth{'+fmt(name)+r'}{}\pdfbookmark[1]{'+fmt(title)+'}{s'+str(i)+'}')
  elif line.startswith('#'):out.append(r'\subsection*{\color{sea}'+fmt(line.lstrip('# '))+'}')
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
  (base/'pdf'/(p.stem+'.pdf')).write_bytes((t/'paper.pdf').read_bytes())
if __name__=='__main__':
 for p in sorted((base/'papers').glob('*.md')):build(p)
