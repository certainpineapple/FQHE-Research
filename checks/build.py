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
# Result IDs belong to physical claims. Publication order is independent of their sequence.
catalog = [
    ('01-jain', 'I', 'A', 'Two-level Jain sequence · 两层 Jain 序列'),
    ('02-charged', 'II', 'BC', 'Charged sectors of the Jain sequence · 两层 Jain 序列的带电扇区'),
    ('03-schur', 'III', 'D', 'Static Schur complement · 静态 Schur 补'),
    ('04-laughlin-oes', 'IV', 'E', 'Laughlin orbital entanglement spectrum · Laughlin 轨道纠缠谱'),
    ('05-holes', 'V', 'F', 'Many quasiholes and particle cuts · 多空穴与粒子切割'),
    ('06-torus', 'VI', 'G', 'Torus zero modes and local pinning · 环面零模与局域钉扎'),
]
names = [row[0] for row in catalog]
numerals = [row[1] for row in catalog]
rows=(base/'checks/results.txt').read_text('utf8').splitlines()
results={k:(anchor,[zh,en],rows[j+1:j+3]) for j in range(0,len(rows),3)
         for k,anchor,zh,en in [rows[j].split('|')]}
def ids(i):
 return [k for k in results if k[0] in catalog[i][2]]

def compile_edition(src):
    """Build a single file in isolation so a downloaded .tex works on its own."""
    with tempfile.TemporaryDirectory(prefix=src.parent.name + '-') as tmp:
        work = Path(tmp)
        shutil.copyfile(src, work / src.name)
        cmd = ['xelatex', '-no-shell-escape', '-halt-on-error', '-file-line-error',
               '-interaction=nonstopmode', src.name]
        # Bookmarks need a second pass. Resolved equation numbers can also move a page break.
        for pass_no in range(1, 5):
            run = subprocess.run(cmd, cwd=work, capture_output=True)
            if run.returncode:
                tail = (run.stdout + run.stderr).decode('utf8', 'replace')[-1600:]
                raise RuntimeError(f'{src.relative_to(base)}\n{tail}')
            log = (work / src.with_suffix('.log').name).read_text('utf8', errors='replace')
            if pass_no >= 2 and not re.search(r'Rerun to get|Rerun LaTeX|Label\(s\) may have changed', log):
                break
        warnings = [line for line in log.splitlines() if re.search(
            r'Overfull|Missing character|undefined|multiply defined|LaTeX Warning|Rerun to get', line)]
        if warnings:
            raise RuntimeError(f'{src.relative_to(base)}\n' + '\n'.join(warnings[:6]))
        print(f'{src.relative_to(base)} compiled cleanly', flush=True)
        return (work / src.name).read_bytes(), (work / src.with_suffix('.pdf').name).read_bytes()


def result_link(page, key, target):
    # An inline citation can wrap to the same left margin as a result ID.
    hits = [pdf.Rect(span['bbox'])
            for block in page.get_text('dict')['blocks']
            for line in block.get('lines', []) for span in line['spans']
            if span['color'] == 0x19334E and span['bbox'][0] < 80
            and span['text'].strip().startswith(key)]
    if len(hits) != 1:
        raise ValueError(f'Expected one cover heading for {key}, found {len(hits)}')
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
        missing = {results[key][0] for key in ids(i)} - chapter.keys()
        if missing:
            raise ValueError(f'{stem}: missing section bookmarks {missing}')
        if min(chapter.values()) != 2:
            raise ValueError(f'{stem}: the result index must fit on the first page')
        index_keys = re.findall(r'\\textbf\{\\color\{navy\}([A-Z][0-9]{2})\\quad', source.decode('utf8'))
        if index_keys != ids(i):
            raise ValueError(f'{stem}: cover index {index_keys} differs from results {ids(i)}')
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


def copy_body(volume, d, offset, cover):
    """Preserve links when a paper loses its cover and named destinations."""
    # Named destinations are document-local. Translate them before closing d.
    volume.insert_pdf(d, from_page=1, links=False)
    destinations = d.resolve_names()
    for j in range(1, len(d)):
        dest = volume[offset+j]
        for link in d[j].get_links():
            kind = link['kind']
            if kind == pdf.LINK_URI:
                dest.insert_link({'kind': kind, 'from': link['from'], 'uri': link['uri']})
                continue
            if kind == pdf.LINK_NAMED:
                entry = destinations[link['nameddest']]
                n = entry['page']
                # PDF named destinations use a bottom-left origin.
                point = pdf.Point(*entry['to']) * d[n].transformation_matrix
            elif kind == pdf.LINK_GOTO:
                n, point = link['page'], link['to']
            else:
                raise ValueError(f'Unexpected link type {kind} on page {j+1}')
            if not 0 <= n < len(d):
                raise ValueError(f'Unresolved link on page {j+1}')
            dest.insert_link({'kind': pdf.LINK_GOTO, 'from': link['from'],
                              'page': offset+n if n else cover,
                              'to': pdf.Point(0, max(0, point.y-40))})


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
                copy_body(volume, d, offset, i)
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


oes_intro=[
 '在磁通 N<sub>φ</sub> = m(N−1) 的球面上，A 占前 ℓ<sub>A</sub> 个轨道，B 占剩余 ℓ<sub>B</sub> 个轨道。记两侧人数为 a、b，d 为 A 的轨道指标和减去 ma(a−1)/2。令 r = ⌈m/2⌉，u = ℓ<sub>A</sub>−1−r(a−1)，v = ℓ<sub>B</sub>−1−r(b−1)。B(d,s,t) 表示 s × t 矩形内大小为 d 的分拆数。',
 'On a sphere at flux N<sub>φ</sub> = m(N−1), take the first ℓ<sub>A</sub> orbitals in A and the remaining ℓ<sub>B</sub> in B. Let a, b be their particle numbers and d the orbital sum in A minus ma(a−1)/2. Put r = ⌈m/2⌉, u = ℓ<sub>A</sub>−1−r(a−1), v = ℓ<sub>B</sub>−1−r(b−1). Write B(d,s,t) for the number of partitions of d in an s × t rectangle.'
]
oes_formula='> rank OEM(a,d) ≤ min { B(d,a,u), B(d,b,v) }'

context = {
  4: (
    '球面上取正整数 p，μ = N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−p(N−1)。h = 2μ+4−N 为空穴数，s = (N−h−4)/2，均取非负整数。最低分支把 h 个洞全放在 Λ₁。C(a,b) 表示二项式系数。',
    'On the sphere take integer p ≥ 1 and put μ = N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−p(N−1). The hole number h = 2μ+4−N and s = (N−h−4)/2 are nonnegative integers. The lowest branch puts all h holes in Λ₁. C(a,b) denotes a binomial coefficient.'),
  5: (
    '平直环面上 p ≥ 2 为偶数，D = 2p+1，N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−pN。固定电子边界扭转，两个 Λ 能级各有 N<sub>φ</sub><sup>∗</sup> 个轨道。C(a,b) 表示二项式系数。',
    'On a flat torus take even p ≥ 2, D = 2p+1 and N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−pN. Fix the electronic boundary twists. Each Λ level has N<sub>φ</sub><sup>∗</sup> orbitals. C(a,b) denotes a binomial coefficient.'),
}

def web(i,en,stem,title,d,chapter,chapters):
 alt=names[i]+('' if en else '.en')
 nav=f"[Overview](../README.md) · [{'中文' if en else 'English'}]({alt}.md) · [PDF](../pdf/{stem}.pdf) · [LaTeX]({names[i]}/{'en' if en else 'zh'}.tex)"
 parts=['# '+title,nav,credit,['点击编号跳至推导。正文按 PDF 原页显示，检索和复制可用 PDF 或排版源文件。','Select a result to jump to its proof. The pages below reproduce the typeset paper. Use the PDF or source to search and copy text.'][en]]
 if i<3:
  parts.append(['球面磁通为 N<sub>φ</sub> = 2Q，有效磁通为 N<sub>φ</sub><sup>∗</sup> = 2Q<sup>∗</sup> = N<sub>φ</sub>−p(N−1)。N<sub>φ,0</sub> 表示原来 2n 粒子的闭壳磁通。m 表示相对角动量。','The spherical flux is N<sub>φ</sub> = 2Q and the effective flux is N<sub>φ</sub><sup>∗</sup> = 2Q<sup>∗</sup> = N<sub>φ</sub>−p(N−1). N<sub>φ,0</sub> denotes the original closed-shell flux for 2n particles. The relative angular momentum is m.'][en])
 if i==1:parts.append(['固定 p ≥ 1，从 N = 2n、N<sub>φ,0</sub> = p(2n−1)+n−2 的闭壳出发。C(a,b) 表示二项式系数。','Fix p ≥ 1 and start at N = 2n, N<sub>φ,0</sub> = p(2n−1)+n−2. C(a,b) denotes a binomial coefficient.'][en])
 if i==1:parts.append(['上层挖洞给出投影前回旋能最低的分支。N = 8 闭壳加一磁通后，最低分支、全部两层像、局域核依次有 15、45、60 个态。三者逐层包含。[固定 h 的一般计数](05-holes.md#manyholes)', 'Putting all holes in the upper level minimizes the CF cyclotron energy before projection. At N = 8 with one added flux, the nested spaces of the lowest branch, both levels, and the local kernel have dimensions 15, 45 and 60. [General fixed-h counts](05-holes.en.md#manyholes)'][en])
 if i==2:parts.append(['静态消元固定全体粒子的最低朗道能级分量，完整态的范数可变。长程谱宽结论适用于这一消元和指定的接触项。', 'Static elimination fixes the all-LLL component while allowing the norm of the full state to vary. The long-range widths concern this prescription and the stated contacts.'][en])
 if i==3:parts.extend([oes_intro[en],oes_formula])
 if i in context:
  parts.append(context[i][en])
  if i==4:parts.append(['[前置结果 B01、B07 与 C01](02-charged.md) · [静态消元 D02](03-schur.md#kernel) · [复算](../VERIFICATION.md#holes)', '[Inputs B01, B07 and C01](02-charged.en.md) · [Static elimination D02](03-schur.en.md#kernel) · [Checks](../VERIFICATION.md#holes)'][en])
  if i==5:parts.append(['[球面条件 A01](01-jain.md#parent) · [环面复算](../VERIFICATION.md#torus)', '[Spherical constraints A01](01-jain.en.md#parent) · [Torus checks](../VERIFICATION.md#torus)'][en])
 for k in ids(i):
  a,t,b=results[k]
  parts.append(f"**[{k} · {t[en]}](#{a.lower()})**\n\n{b[en]}")
 if i==0:
  parts.extend([['**六体条件**　对每个子集，分别排斥低于 (p−1, 3p−1, 6p, 10p+1) 的二至五体通道。在六体 m = 15p+3 处只排斥一个多重态。以下等式使用式 (16) 定义的标号单项式系数。','**Six-body condition**  Exclude every channel below the two- through five-body thresholds (p−1, 3p−1, 6p, 10p+1), respectively. At six-body m = 15p+3 exclude a single multiplet. The labeled coefficients in the condition below are defined in Eq. (16).'][en],
  '> (3p+1)² a₁₁ + (9p³+43p²+19p+1) a₀₁ − 4(p−1)²(2p+1) a₀₀ = 0',
  '[2/5 · m = 33](#functional)　49 a₁₁ + 283 a₀₁ − 20 a₀₀ = 0',
  ['[A09](#rotation) 的单个旋转平均算符可以排斥多个多重态。[系数方程与维数复算](../VERIFICATION.md#rotation)','The single averaged operator in [A09](#rotation) can exclude many multiplets. [Coefficient equations and dimension checks](../VERIFICATION.md#rotation)'][en]])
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

# Include an ID only when the published Lean proofs cover its full statement.
lean_results = {
 'A01': 'N = 2n ≥ 4, p ≥ 1',
 'A02': 'N = 2n ≥ 4, p ≥ 1',
 'A03': 'N = 2n ≥ 6, p ≥ 1',
 'A04': 'N = 2n ≥ 6, p, q ≥ 1',
 'B01': 'p ≥ 1, N<sub>φ</sub><sup>∗</sup> ≥ 0, N ≥ N<sub>φ</sub><sup>∗</sup>+4',
}

def lean_coverage():
 count, total = len(lean_results), len(results)
 intro = (f'**[Lean 4](lean/COVERAGE.md)** · This repository includes complete Lean proofs for **{count} of {total} results**. '
          f'本仓库列出的 **{total} 项成果**中，以下 **{count} 项**已公开完整的 Lean 证明。')
 table = ['| ID | Result | 结论 | Integer parameters · 整数参数范围 |', '|---|---|---|---|']
 for key, scope in lean_results.items():
  zh, en = results[key][1]
  table.append(f'| [{key}](lean/COVERAGE.md#{key.lower()}) | {en} | {zh} | {scope} |')
 return intro + '\n\n' + '\n'.join(table)

def overview(titles):
 parts=['# FQHE Research · 分数量子霍尔研究',credit,
 '''## Overview

[Research papers · 六篇中英文稿](#papers--研究稿) · [Results · 按编号查证明](#results) · [Lean 4](lean/COVERAGE.md) · [Checks · 核验](VERIFICATION.md) · [Sources · 文献](CITATIONS.md)

We construct **exact local parent Hamiltonians for fully projected two-level Jain states** in the lowest Landau level (LLL). On the sphere this covers the positive sequence **ν = 2/(2p+1)** for every integer p ≥ 1 at nonnegative effective flux, including zero. The Jastrow exponent p is even for fermions (2/5, 2/9, …) and odd for bosons (2/3, 2/7, …).

**[Unique densest zero mode](papers/01-jain.en.md#parent)** · At N = 2n ≥ 4 and N<sub>φ</sub> = p(N−1)+n−2 the kernel is the line through the projected Jain state. There are no zero modes below this flux. Two- through five-body clustering leaves ⌊(N+2)/4⌋ singlets, precisely the [singlets squeezed from the Jain root](papers/01-jain.en.md#squeezing). This proves the [Regnault–Bernevig–Haldane count](https://arxiv.org/pdf/0901.2121#page=4) at 2/5. For N ≥ 6, excluding one more multiplet at relative angular momentum m = 15p+3 (33 at 2/5) suffices. [Six-body minimality](papers/01-jain.en.md#minimality) holds for rotationally invariant interactions at fixed pseudopotential cutoff on sufficiently large closed shells. The thermodynamic gap remains unknown.

**[Quasiholes on the sphere](papers/05-holes.en.md#manyholes)** · Fix p and the number h ≥ 1 of holes. In the lowest composite-fermion (CF) branch all holes are in the upper occupied Λ level, minimizing the CF cyclotron energy before projection. The [static Schur complement](papers/03-schur.en.md#kernel) keeps all projected configurations of the two levels. The local parent has still more zero modes for sufficiently large N. The dimensions of these three nested spaces approach the ratio **1 ∶ 2<sup>h</sup> ∶ 3<sup>h</sup>**. By the [particle-cut theorem](papers/05-holes.en.md#particlesupport), selecting either CF space exactly as the kernel of a sum of positive terms requires body order at least **1+⌊(N−h−4)/(2(p+1))⌋** for N = 2s+h+4 with s ≥ 1.

**[Quasiholes on a torus](papers/06-torus.en.md#torus)** · For even p ≥ 2 and N = 2n ≥ 6 the densest kernel has dimension 2p+1 on every flat torus at any electronic boundary twist. Magnetic translates of the projected state span it. With h prescribed upper-level holes and at least three CFs left in that level, [local pins](papers/06-torus.en.md#pinning) select exactly 2p+1 states. Here the hole positions are fixed in advance. The dimension of the span over positions leaves the full unpinned count open for h > 0.

**[Static elimination](papers/03-schur.en.md#threshold)** · The first connected pseudopotential with nondecaying spectral width occurs at order five for p = 1, 2 and four for p ≥ 3. This is a long-range cost of the specified static minimization. [Single-quasiparticle zero-mode exclusion](papers/02-charged.en.md#singleparticle) also leaves the ordering of positive energies open.

**[Laughlin orbital entanglement](papers/04-laughlin-oes.en.md#bound)** · For a single cut on a finite sphere, the rank in each block is bounded by the smaller of two partition counts at ν = 1/m. Every block saturates the bound at [bosonic 1/2](papers/04-laughlin-oes.en.md#bosons) and [fermionic 1/3](papers/04-laughlin-oes.en.md#fermions).

## 研究概述

我们在最低朗道能级内为**完全投影的两层 Jain 态**构造精确局域母哈密顿量。球面结果覆盖非负有效磁通下的整个正向序列 **ν = 2/(2p+1)**。Jastrow 幂次 p 取任意正整数，偶数给费米子（2/5、2/9 等），奇数给玻色子（2/3、2/7 等）。

**[唯一最密零模](papers/01-jain.md#parent)**　球面 N = 2n ≥ 4，磁通 N<sub>φ</sub> = p(N−1)+n−2 时，投影 Jain 态张成整个核。更低磁通无零模。二至五体的聚类约束留下 ⌊(N+2)/4⌋ 个单态，恰好是 [Jain 根支配的全部单态](papers/01-jain.md#squeezing)。在 2/5 得到 [Regnault、Bernevig 和 Haldane 猜想的计数](https://arxiv.org/pdf/0901.2121#page=4)。N ≥ 6 时，在六体相对角动量 m = 15p+3 处再排斥一份多重态就能选出目标态，2/5 对应 m = 33。对旋转不变的相互作用，固定赝势截断后，[六体在充分大的闭壳上也是必要的](papers/01-jain.md#minimality)。热力学能隙尚未确定。

**[球面自由空穴](papers/05-holes.md#manyholes)**　固定 p 和空穴数 h ≥ 1。按投影前的复合费米子（CF）回旋能排序，最低分支只在已占据的上层 Λ 能级挖洞。[静态 Schur 补](papers/03-schur.md#kernel)保留两层内所有空穴构型的投影像。尺寸充分大时，局域母模型还保留额外零模。这三个空间的维数比趋于 **1 ∶ 2<sup>h</sup> ∶ 3<sup>h</sup>**。由[粒子切割支撑定理](papers/05-holes.md#particlesupport)，当 N = 2s+h+4、s ≥ 1 时，要用半正定项之和恰好选出最低分支或整个两层像，最高体数至少为 **1+⌊(N−h−4)/(2(p+1))⌋**。

**[环面与局域钉扎](papers/06-torus.md#torus)**　对偶数 p ≥ 2，闭壳 N = 2n ≥ 6，在任意平直环面和电子边界扭转下，投影态的磁平移张成 2p+1 维最密核。指定上层 h 个空穴的位置，且该层仍有至少三个 CF 时，[局域钉扎](papers/06-torus.md#pinning)精确留下 2p+1 个态。逐个位置求解后可算出它们的线性张成维数。h > 0 时，撤去钉扎后的完整计数仍未确定。

**[静态消元的长程代价](papers/03-schur.md#threshold)**　对指定的消元方式，谱宽在大相对角动量下不衰减的不可约项首次出现在五体（p = 1、2）或四体（p ≥ 3）。静态极小化和[单准粒子扇区无零模](papers/02-charged.md#singleparticle)均未确定正能量的排序。

**[Laughlin 轨道纠缠谱](papers/04-laughlin-oes.md#bound)**　球面任意有限尺寸、一次轨道切割时，ν = 1/m 各分块的秩至多是两侧分拆数的较小值。[玻色 1/2](papers/04-laughlin-oes.md#bosons) 和[费米 1/3](papers/04-laughlin-oes.md#fermions) 逐块达到上界。

## Quasihole counts · 球面准空穴计数

| Sector · 扇区 | Lowest CF branch · 最低分支 | Full two-level image · 两层像 | Local zero modes · 局域核 |
|---|---:|---:|---:|
| [One hole · 单空穴](papers/02-charged.en.md#singlehole), N = 2n+1, n ≥ 4 | n+2 | 2n+2 | 3n |
| [Two holes · 双空穴](papers/02-charged.md#smallshells), N = 8 | 15 | 45 | 60 |
| [Two holes · 双空穴](papers/02-charged.en.md#twoholes), N = 2n, n ≥ 8 | C(n+2,2) | C(2n+2,2) | (9n²−11n+8)/2 |

The entries are nested dimensions. C(a,b) denotes a binomial coefficient. One extra flux at fixed even N creates two holes. 各列为空间维数，从左到右逐层包含。C(a,b) 表示二项式系数。固定偶数粒子数，闭壳加一个磁通产生两个空穴。''',
 lean_coverage(),
 '## Papers · 研究稿',
 '**Six papers in English and Chinese** · [Reading guide](pdf/overview-en.pdf) · [Collected papers](pdf/FQHE-en.pdf) · [References](CITATIONS.md) · [Checks](VERIFICATION.md)',
 '**六篇中英文研究稿** · [六页导读](pdf/overview-zh.pdf) · [中文合订本](pdf/FQHE-zh.pdf) · [文献与范围](CITATIONS.md) · [复算与编译](VERIFICATION.md)']
 links=['| Paper | English PDF | 中文 PDF | Online · 在线阅读 | LaTeX |','|---|---|---|---|---|']
 for i,name in enumerate(names):
  zh,en=titles[0][i],titles[1][i]
  links.append(f"| {numerals[i]} | [{en}](pdf/{name}.en.pdf) | [{zh}](pdf/{name}.pdf) | [English](papers/{name}.en.md) · [中文](papers/{name}.md) | [EN](papers/{name}/en.tex) · [中文](papers/{name}/zh.tex) |")
 parts+=['\n'.join(links),'[Human and AI contributions · 贡献说明](AI_CONTRIBUTIONS.md) — ChatGPT contributed to the derivations and writing. These working papers are open for review. 本辑为供复核的研究稿，ChatGPT 参与了推导与写作。','## Results',
 'Result IDs stay with the claims across revisions, so the numbering may have gaps. Each result links to the proof in both languages. C(a,b) denotes a binomial coefficient. The first six pages of each collected PDF form a clickable index. 编号跟随结论保留，可能不连续。每项均可跳至中英文推导。C(a,b) 表示二项式系数。合订本前六页可点击跳转。',
  '**I–III** · N<sub>φ</sub> = 2Q is the spherical flux, N<sub>φ</sub><sup>∗</sup> = 2Q<sup>∗</sup> = N<sub>φ</sub>−p(N−1) the effective flux and N<sub>φ,0</sub> = p(2n−1)+n−2 the reference flux for a closed shell of 2n particles. For a group of k particles in the LLL, J is the group angular momentum, M its magnetic quantum number and m = kQ−J the relative angular momentum.',
  '前三篇用 N<sub>φ</sub> = 2Q 表示球面磁通，N<sub>φ</sub><sup>∗</sup> = 2Q<sup>∗</sup> = N<sub>φ</sub>−p(N−1) 表示有效磁通，N<sub>φ,0</sub> = p(2n−1)+n−2 表示 2n 粒子的闭壳参考磁通。最低朗道能级内，k 粒子组的总轨道角动量为 J，磁量子数为 M，相对角动量为 m = kQ−J。']
 for i,name in enumerate(names):
  parts.append('### ' + numerals[i] + ' · ' + catalog[i][3])
  if i in context:
   parts.extend([context[i][1], context[i][0]])
  if i==0:parts.append('**[Interaction · 相互作用](papers/01-jain.md#functional)**　[English](papers/01-jain.en.md#functional)\n\nFor k = 2, 3, 4, 5 exclude m below (p−1, 3p−1, 6p, 10p+1), respectively. At k = 6 impose the following condition at m = 15p+3 with Eq. (16) defining the coefficients. 二至五体排斥上述阈值以下的所有通道。六体只在 m = 15p+3 施加下式，系数定义见式 (16)。\n\n> (3p+1)² a₁₁ + (9p³+43p²+19p+1) a₀₁ − 4(p−1)²(2p+1) a₀₀ = 0')
  if i==0:parts.extend([
   '[A06](papers/01-jain.en.md#reduction) counts individual multiplets. At 2/5, N = 12, the single averaged test in A09 excludes 197 of them. The reduced model uses four. [Contact operators](papers/01-jain.en.md#contact) · [Coefficient tables](checks/contact_tables/) · [Checks](VERIFICATION.md#rotation)',
   '[A06](papers/01-jain.md#reduction) 逐个计数多重态。2/5、N = 12 时，A09 的单个平均算符排斥 197 份多重态，精简模型只需四份。[接触算符](papers/01-jain.md#contact) · [任意 p 的系数表](checks/series_contact.py) · [复算](VERIFICATION.md#rotation)'])
  if i==1:parts.extend([
   'For every p ≥ 1 start with N = 2n particles at flux N<sub>φ,0</sub> = p(2n−1)+n−2. We can [recover the CF amplitudes](papers/02-charged.en.md#inversion) in the lowest quasihole and quasiparticle branches even when several flux quanta are added or removed, within the ranges in B02. Adding one quantum creates two quasiholes. For n ≥ 4, any [fixed positive local terms with flux-independent highest-weight tests](papers/02-charged.en.md#support) that individually annihilate every sufficiently large closed shell must retain extra zero modes beyond the entire two-level CF image.',
   '对每个 p ≥ 1，从 N = 2n、N<sub>φ,0</sub> = p(2n−1)+n−2 的闭壳层出发。在 B02 给出的范围内，即使增减多个磁通量子，仍能从最低准空穴和准粒子分支的电子态[反推出 CF 振幅](papers/02-charged.md#inversion)。增加一个磁通量子产生两个准空穴。当 n ≥ 4 时，只要[最高权条件与磁通无关的局域正项](papers/02-charged.md#support)逐项湮灭所有充分大的闭壳层 Jain 态，在全部两层 CF 投影像之外就必然还有额外零模。',
   'The counts use H of Paper I or its equal-kernel reduction. The test in A09 can leave extra states at higher flux. 这里采用第一篇的 H 或等核精简模型。加磁通后，A09 的检验可能留下额外零模。',
   '**B03** and **B07** count the one- and two-hole kernels for the specified parent. **C01** gives a lower bound for the broader class of fixed positive local terms, for any fixed hole number. B03、B07 给出指定母模型的单、双空穴完整计数。C01 给出更一般的固定局域正项在任意固定空穴数的下界。[证书与复算 · Certificates](VERIFICATION.md#series)'])
  if i==2:parts.extend([
   'The variational kernel identity holds for any finite positive operator. For the stated pair contacts the CF identification requires N<sub>φ</sub>−p(N−1) ≥ 0. The long-range bounds hold at fixed p. Only p = 2 uses the original TK interaction and its quoted numerical constants.',
   '消元的核恒等式适用于任意有限维正半定算符。对本文接触模型，两层 CF 解释要求 N<sub>φ</sub>−p(N−1) ≥ 0。长程下界对每个固定 p 成立，原 TK 模型的具体数值仅用于 p = 2。'])
  if i==3:parts.extend([oes_intro[1],oes_intro[0],oes_formula,'Equality holds at m = 2 and 3. The result counts orbital entanglement levels and gives no estimate of their spacings. 这里 m = 2、3 时逐块取等号，未估计能级间距。'])
  if i==4:parts.append('[Proof inputs and checks · 证明依据与复算](VERIFICATION.md#holes) · [II · Two holes](papers/02-charged.en.md#twoholes) · [第二篇 · 双空穴](papers/02-charged.md#twoholes)')
  if i==5:parts.append('[Boundary conditions and checks · 边界条件与复算](VERIFICATION.md#torus) · [I · Sphere](papers/01-jain.en.md#parent) · [第一篇 · 球面](papers/01-jain.md#parent)')
  table=['| ID | English | 中文 |','|---|---|---|']
  for k in ids(i):
   a,t,b=results[k]
   label = f'{k} · [Lean](lean/COVERAGE.md#{k.lower()})' if k in lean_results else k
   table.append(f'| {label} | [**{t[1]}**](papers/{name}.en.md#{a.lower()}) · {b[1]} | [**{t[0]}**](papers/{name}.md#{a.lower()}) · {b[0]} |')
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
    if len(rows) % 3 or len(results)*3 != len(rows) or set().union(*(set(ids(i)) for i in range(len(names)))) != set(results):
        raise ValueError('Malformed, duplicate or unassigned entry in checks/results.txt')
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
        for name in names:
            anchors = [json.loads((logs / f'{name}-{lang}-build.json').read_text('utf8'))['sections']
                       for lang in ('zh', 'en')]
            if list(anchors[0]) != list(anchors[1]):
                raise ValueError(f'{name}: different section order between the two editions')
        overview(titles)


if __name__ == '__main__':
    main()
