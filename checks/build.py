"""Compile independent English and Chinese manuscripts and build the reading editions."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import pymupdf as pdf
from PIL import Image

base = Path(__file__).resolve().parents[1]
papers = base / 'papers'
output = base / 'pdf'
logs = base / 'logs'

# Compatibility for notes that import these two helpers. Papers have their own preambles.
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

credit='prepared by Xiang-Jian Hou with advice from Ying-Hai Wu'
names=['01-jain','02-charged','03-schur']
rows=(base/'checks/results.txt').read_text('utf8').splitlines()
results={k:(anchor,[zh,en],rows[j+1:j+3]) for j in range(0,len(rows),3)
         for k,anchor,zh,en in [rows[j].split('|')]}
def ids(i):
 return [k for k in results if k[0] in ('A','BC','D')[i]]

def compile_edition(src):
    """Build a single file in isolation so a downloaded .tex works on its own."""
    with tempfile.TemporaryDirectory(prefix=src.parent.name + '-') as tmp:
        work = Path(tmp)
        shutil.copyfile(src, work / src.name)
        cmd = ['xelatex', '-no-shell-escape', '-halt-on-error', '-file-line-error',
               '-interaction=nonstopmode', src.name]
        # Bookmarks go through the .out file, so always run at least twice.
        for _ in range(2):
            run = subprocess.run(cmd, cwd=work, capture_output=True)
            if run.returncode:
                tail = (run.stdout + run.stderr).decode('utf8', 'replace')[-1600:]
                raise RuntimeError(f'{src.relative_to(base)}\n{tail}')
        log = (work / src.with_suffix('.log').name).read_text('utf8', errors='replace')
        warnings = [line for line in log.splitlines() if re.search(
            r'Overfull|Missing character|undefined|multiply defined|LaTeX Warning|Rerun to get', line)]
        if warnings:
            raise RuntimeError(f'{src.relative_to(base)}\n' + '\n'.join(warnings[:6]))
        print(f'{src.relative_to(base)} compiled cleanly', flush=True)
        return (work / src.name).read_bytes(), (work / src.with_suffix('.pdf').name).read_bytes()


def result_link(page, key, target):
    hits = page.search_for(key)
    if not hits or hits[0].x0 >= 80:
        raise ValueError(f'No index entry for {key}')
    r = hits[0]
    page.insert_link({'kind': pdf.LINK_GOTO, 'from': pdf.Rect(64, r.y0-1, 530, r.y1+1),
                      'page': target, 'to': pdf.Point(0, 0)})


def publish(i, en, source, raw):
    lang = ['zh', 'en'][en]
    stem = names[i] + ('.en' if en else '')
    with pdf.open(stream=raw, filetype='pdf') as d:
        title = d.metadata['title']
        anchors = re.findall(r'^\\papersection\{(\w+)\}', source.decode('utf8'), re.M)
        chapters = d.get_toc()
        if (not title or not anchors or anchors[-1] != 'Credits' or
                len(anchors) != len(set(anchors)) or len(anchors) != len(chapters)):
            raise ValueError(f'{stem}: check paper title, section keys and PDF bookmarks')
        chapter = {a: n for a, (_, _, n) in zip(anchors[:-1], chapters)}
        if min(chapter.values()) != 2:
            raise ValueError(f'{stem}: the result index must fit on the first page')
        for k in ids(i):
            result_link(d[0], k, chapter[results[k][0]] - 1)
        web(i, en, stem, title, d, chapter, chapters)
        data = d.tobytes(garbage=4, deflate=True)
        path = output / (stem + '.pdf')
        path.write_bytes(data)
        info = {'name': names[i] + '-' + lang, 'source': hashlib.sha256(source).hexdigest(),
                'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data),
                'pages': len(d), 'warnings': [], 'sections': chapter}
        (logs / (info['name'] + '-build.json')).write_text(
            json.dumps(info, ensure_ascii=False, indent=2) + '\n', encoding='utf8')
    return path, title, chapter


def bind(en, books):
    """Create the guide and collection only from a full set of freshly built papers."""
    lang = ['zh', 'en'][en]
    toc = [[1, title, i+1] for i, (_, title, _) in enumerate(books)]
    with pdf.open() as guide, pdf.open() as volume:
        for path, _, _ in books:
            with pdf.open(path) as d:
                guide.insert_pdf(d, from_page=0, to_page=0, links=False)
        guide.set_toc(toc)
        guide.set_metadata({'title': 'FQHE Research · ' + ['成果导读', 'Reading guide'][en]})
        guide.save(output / f'overview-{lang}.pdf', garbage=4, deflate=True)
        volume.insert_pdf(guide)
        contents = [[1, ['导读与目录', 'Guide and contents'][en], 1]] + [[2, t, n] for _, t, n in toc]
        for i, (path, title, chapter) in enumerate(books):
            offset = len(volume) - 1
            with pdf.open(path) as d:
                volume.insert_pdf(d, from_page=1)
                contents.append([1, title, offset+2])
                contents.extend([[2, t, offset+n] for _, t, n in d.get_toc()])
            for k in ids(i):
                result_link(volume[i], k, chapter[results[k][0]] - 1 + offset)
            for j in range(offset+1, len(volume)):
                volume[j].insert_link({'kind': pdf.LINK_GOTO, 'from': pdf.Rect(60, 27, 165, 61),
                                       'page': i, 'to': pdf.Point(0, 0)})
        volume.set_toc(contents)
        volume.set_metadata({'title': 'FQHE Research · ' + ['中文合订本', 'Collected papers'][en]})
        volume.save(output / f'FQHE-{lang}.pdf', garbage=4, deflate=True)


def web(i,en,stem,title,d,chapter,chapters):
 alt=names[i]+('' if en else '.en')
 nav=f"[Overview](../README.md) · [{'中文' if en else 'English'}]({alt}.md) · [PDF](../pdf/{stem}.pdf) · [LaTeX]({names[i]}/{'en' if en else 'zh'}.tex)"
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

def overview(titles):
 parts=['# FQHE Research · 分数量子霍尔研究',credit,
 '''## Overview

In the composite fermion (CF) description of the fractional quantum Hall effect, two filled Λ levels give the Jain state at ν = 2/5. We construct an [**exact local parent Hamiltonian for the fully projected Jain 2/5 state**](papers/01-jain.en.md#parent) acting entirely within the electronic lowest Landau level (LLL). On the sphere, the Jain state is its unique densest zero mode for every even N ≥ 4.

**[Six-body correlations](papers/01-jain.en.md#clustering)** fix the ground state. The two- through five-body clustering conditions leave ⌊(N+2)/4⌋ rotational singlets. At 2/5, excluding [one multiplet at six-particle relative angular momentum m = 33](papers/01-jain.en.md#functional) selects the Jain state for N ≥ 6. The construction extends to the two-level Jain sequence ν = 2/(2p+1) for all integers p ≥ 1. A positive bulk gap in the thermodynamic limit remains unproved.

**[Quasihole counting at 2/5](papers/02-charged.en.md#singlehole)** reveals an extra branch. For N = 2n+1 electrons at flux 5n−1 with n ≥ 4, the two ordinary CF hole multiplets account for 2n+2 states. The local Hamiltonian has **3n zero modes**. The additional n−2 states form one multiplet in which a collective exciton accompanies the hole.

**[Eliminating the higher Landau level](papers/03-schur.en.md#kernel)** by taking the static Schur complement of the two-level Trugman–Kivelson interaction gives the same closed-shell Jain state and exactly **2n+2 single-quasihole zero modes**. The resulting interaction is long-ranged. The spectral width of its [irreducible five-body pseudopotentials](papers/03-schur.en.md#plane) stays bounded away from zero as relative angular momentum grows.

## 研究概述

在分数量子霍尔效应的复合费米子（CF）图像中，Jain 2/5 态对应两条填满的 Λ 能级。我们在电子的最低朗道能级（LLL）内构造了[**完全投影 Jain 2/5 态的精确局域母哈密顿量**](papers/01-jain.md#parent)。在球面上，只要粒子数 N ≥ 4 且为偶数，Jain 态就是唯一最密零模。

**[六体关联与基态唯一性](papers/01-jain.md#clustering)**　仅对二至五个粒子重合时波函数的消失阶数施加下界，仍会留下 ⌊(N+2)/4⌋ 个旋转单态。对于 N ≥ 6 的 Jain 2/5 态，只需再排斥[六粒子相对角动量 m = 33 通道中的一个多重态](papers/01-jain.md#functional)，就能唯一选出基态。该构造适用于整个两层 Jain 序列 ν = 2/(2p+1)，其中 p 为正整数。热力学极限下是否存在正的体能隙仍未证明。

**[2/5 态的准空穴计数](papers/02-charged.md#singlehole)**　取 N = 2n+1 个电子、磁通 5n−1，n ≥ 4。在两条 Λ 能级中任选一层留下一个空穴，共有 2n+2 个态。局域母哈密顿量恰有 **3n 个零模**。多出的 n−2 个态组成一个多重态，对应一个空穴伴随一个集体激子。

**[消去高朗道能级后的局域性](papers/03-schur.md#kernel)**　对两条电子朗道能级上的 Trugman–Kivelson 相互作用取静态 Schur 补，闭壳层仍得到同一个 Jain 态，单准空穴扇区恰有 **2n+2 个零模**。消元产生了长程相互作用，即使相对角动量任意大，[不可约五体赝势](papers/03-schur.md#plane)的谱宽仍有正的下界。''',
 '## Papers · 研究稿',
 '**Three papers in English and Chinese** · [Reading guide](pdf/overview-en.pdf) · [Collected papers](pdf/FQHE-en.pdf) · [References](CITATIONS.md) · [Checks](VERIFICATION.md)',
 '**三篇中英文研究稿** · [三页导读](pdf/overview-zh.pdf) · [中文合订本](pdf/FQHE-zh.pdf) · [文献与范围](CITATIONS.md) · [复算与编译](VERIFICATION.md)']
 links=['| Paper | English PDF | 中文 PDF | Online · 在线阅读 | LaTeX |','|---|---|---|---|---|']
 for i,name in enumerate(names):
  zh,en=titles[0][i],titles[1][i]
  links.append(f"| {'I'*(i+1)} | [{en}](pdf/{name}.en.pdf) | [{zh}](pdf/{name}.pdf) | [English](papers/{name}.en.md) · [中文](papers/{name}.md) | [EN](papers/{name}/en.tex) · [中文](papers/{name}/zh.tex) |")
 parts+=['\n'.join(links),'[Human and AI contributions · 贡献说明](AI_CONTRIBUTIONS.md) — ChatGPT contributed to the derivations and writing. These working papers are open for review. 本辑为供复核的研究稿，ChatGPT 参与了推导与写作。','## Results',
 'Each result links to the proof in both languages. C(a,b) denotes a binomial coefficient. The first three pages of each collected PDF form a clickable index. 下面每项均可跳至中英文推导。C(a,b) 表示二项式系数。合订本前三页可点击跳转。']
 for i,name in enumerate(names):
  parts.append(['### I · Closed shells · 闭壳层','### II · Charged sectors at 2/5 · 带电扇区','### III · Static elimination · 静态消元'][i])
  if i==0:parts.append('**[Interaction · 相互作用](papers/01-jain.md#functional)**　[English](papers/01-jain.en.md#functional)\n\nFor k = 2, 3, 4, 5 exclude m below (p−1, 3p−1, 6p, 10p+1), respectively. At k = 6 impose the following condition at m = 15p+3 with Eq. (16) defining the coefficients. 二至五体排斥上述阈值以下的所有通道。六体只在 m = 15p+3 施加下式，系数定义见式 (16)。\n\n> (3p+1)² a₁₁ + (9p³+43p²+19p+1) a₀₁ − 4(p−1)²(2p+1) a₀₀ = 0')
  if i==1:parts.extend([
   'Start with a closed shell of N = 2n electrons at flux F₀ = 5n−4. We [recover the CF amplitudes](papers/02-charged.en.md#inversion) from the projected electronic wave function in the lowest quasihole and quasiparticle branches. Adding one flux quantum creates two quasiholes. Any [fixed positive local constraints](papers/02-charged.en.md#support) that individually annihilate every sufficiently large closed shell must retain extra zero modes beyond the lowest CF branch.',
   '从 N = 2n 个电子、磁通 F₀ = 5n−4 的闭壳层出发。对最低的准空穴和准粒子分支，我们可以从投影后的电子波函数[反推出各个 CF 构型的振幅](papers/02-charged.md#inversion)。增加一个磁通量子会产生两个准空穴。只要[固定的局域正项](papers/02-charged.md#support)逐项湮灭所有充分大的闭壳层 Jain 态，最低 CF 分支之外就必然还有额外零模。',
   '**B03** gives an exact count. **C01** gives a lower bound. B03 为精确计数，C01 为下界。'])
  table=['| ID | English | 中文 |','|---|---|---|']
  for k in ids(i):
   a,t,b=results[k]
   table.append(f'| {k} | [**{t[1]}**](papers/{name}.en.md#{a.lower()}) · {b[1]} | [**{t[0]}**](papers/{name}.md#{a.lower()}) · {b[0]} |')
  parts.append('\n'.join(table))
 (base/'README.md').write_text('\n\n'.join(parts)+'\n','utf8')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('papers', nargs='*', metavar='PAPER', help='default: all of ' + ', '.join(names))
    parser.add_argument('--lang', choices=['zh', 'en'], help='default: build both languages')
    args = parser.parse_args()
    unknown = set(args.papers) - set(names)
    if unknown:
        parser.error('unknown paper: ' + ', '.join(sorted(unknown)))
    selected = [i for i, name in enumerate(names) if not args.papers or name in args.papers]
    languages = [en for en, lang in enumerate(['zh', 'en']) if args.lang in (None, lang)]
    jobs = {(en, i): papers / names[i] / ('en.tex' if en else 'zh.tex')
            for en in languages for i in selected}
    with ThreadPoolExecutor(max_workers=3) as pool:
        compiled = dict(zip(jobs, pool.map(compile_edition, jobs.values())))
    output.mkdir(exist_ok=True)
    logs.mkdir(exist_ok=True)
    titles = {}
    for en in languages:
        books = [publish(i, en, *compiled[en, i]) for i in selected]
        if len(books) == len(names):
            bind(en, books)
            titles[en] = [title for _, title, _ in books]
    if len(titles) == 2:
        overview(titles)


if __name__ == '__main__':
    main()
