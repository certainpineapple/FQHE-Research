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
names=['01-jain','02-charged','03-schur','04-laughlin-oes']
numerals=['I','II','III','IV']
rows=(base/'checks/results.txt').read_text('utf8').splitlines()
results={k:(anchor,[zh,en],rows[j+1:j+3]) for j in range(0,len(rows),3)
         for k,anchor,zh,en in [rows[j].split('|')]}
def ids(i):
 return [k for k in results if k[0] in ('A','BC','D','E')[i]]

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


oes_intro=[
 '在磁通 F = m(N−1) 的球面上，A 占前 ℓₐ 个轨道，B 占剩余 ℓᵦ 个轨道。记两侧人数为 a、b，d 为 A 的轨道指标和减去 ma(a−1)/2。令 r = ⌈m/2⌉，u = ℓₐ−1−r(a−1)，v = ℓᵦ−1−r(b−1)。B(d,s,t) 表示 s × t 矩形内大小为 d 的分拆数。',
 'On a sphere at flux F = m(N−1), take the first ℓₐ orbitals in A and the remaining ℓᵦ in B. Let a, b be their particle numbers and d the orbital sum in A minus ma(a−1)/2. Put r = ⌈m/2⌉, u = ℓₐ−1−r(a−1), v = ℓᵦ−1−r(b−1). Write B(d,s,t) for the number of partitions of d in an s × t rectangle.'
]
oes_formula='> rank OEM(a,d) ≤ min { B(d,a,u), B(d,b,v) }'

def web(i,en,stem,title,d,chapter,chapters):
 alt=names[i]+('' if en else '.en')
 nav=f"[Overview](../README.md) · [{'中文' if en else 'English'}]({alt}.md) · [PDF](../pdf/{stem}.pdf) · [LaTeX]({names[i]}/{'en' if en else 'zh'}.tex)"
 parts=['# '+title,nav,credit,['点击编号跳至推导。正文按 PDF 原页显示，检索和复制可用 PDF 或排版源文件。','Select a result to jump to its proof. The pages below reproduce the typeset paper. Use the PDF or source to search and copy text.'][en]]
 if i==1:parts.append(['从费米 2/5 闭壳出发，N = 2n，F₀ = 5n−4。C(a,b) 表示二项式系数。','Start at the fermionic 2/5 closed shell with N = 2n and F₀ = 5n−4. C(a,b) denotes a binomial coefficient.'][en])
 if i==3:parts.extend([oes_intro[en],oes_formula])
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

# Include an ID only when the published Lean proofs cover its full statement.
lean_results = {
 'A01': 'N = 2n ≥ 4, p ≥ 1',
 'A02': 'N = 2n ≥ 4, p ≥ 1',
 'A03': 'N = 2n ≥ 6, p ≥ 1',
}

def lean_coverage():
 count, total = len(lean_results), len(results)
 intro = (f'**[Lean 4](lean/COVERAGE.md)** · This repository includes complete Lean proofs for **{count} of {total} results**. '
          f'本仓库列出的 **{total} 项成果**中，以下 **{count} 项**已公开完整的 Lean 证明。')
 table = ['| ID | Result | 结论 | Range · 适用范围 (n, p ∈ ℤ) |', '|---|---|---|---|']
 for key, scope in lean_results.items():
  zh, en = results[key][1]
  table.append(f'| [{key}](lean/COVERAGE.md#{key.lower()}) | {en} | {zh} | {scope} |')
 return intro + '\n\n' + '\n'.join(table)

def overview(titles):
 parts=['# FQHE Research · 分数量子霍尔研究',credit,
 '''## Overview

[Jain parent Hamiltonians](papers/01-jain.en.md) · [Charged sectors](papers/02-charged.en.md) · [Static elimination](papers/03-schur.en.md) · [Laughlin orbital entanglement](papers/04-laughlin-oes.en.md) · [Lean 4 · Build and audit · 编译与核验](lean/README.md)

We construct an [**exact local parent Hamiltonian**](papers/01-jain.en.md#parent) for every **fully projected Jain state** in the **two-level sequence ν = 2/(2p+1)** at nonnegative effective flux and integer p ≥ 1. The Hamiltonian acts entirely in the lowest Landau level (LLL). In the composite fermion (CF) description of the fractional quantum Hall effect, two Λ levels are filled and p is the exponent of the Jastrow factor. Even p gives fermions (2/5, 2/9, 2/13, …) and odd p gives bosons (2/3, 2/7, 2/11, …).''',
 lean_coverage(),
 '''**[Unique densest zero mode](papers/01-jain.en.md#parent)** · On the sphere, for every closed shell N = 2n ≥ 4, the projected state is the only zero mode at flux F = p(N−1)+n−2. There are no zero modes at lower flux. The [two- through five-body clustering conditions](papers/01-jain.en.md#clustering) alone leave ⌊(N+2)/4⌋ singlets at F. For N ≥ 6, excluding [one six-body multiplet](papers/01-jain.en.md#functional) at relative angular momentum **m = 15p+3** selects the Jain state. For the fermionic Jain 2/5 state this gives m = 33. Whether this model has a positive thermodynamic gap is unknown.

**[Four multiplets and local contact operators](papers/01-jain.en.md#reduction)** · For 2/5 the four multiplets at (k,m) = (3,3), (4,10), (5,20), (6,33) suffice. The [explicit contact derivatives](papers/01-jain.en.md#contact) reproduce this reduced Hamiltonian on the whole LLL. The full model has the same zero modes at positive couplings. [Exact tables](checks/contact_tables/)

**[Finite-size Laughlin orbital entanglement spectrum](papers/04-laughlin-oes.en.md#bound)** · For a single orbital cut on the sphere we prove the partition-count upper bound for every ν = 1/m. **Every block saturates it at [bosonic 1/2](papers/04-laughlin-oes.en.md#bosons) and [fermionic 1/3](papers/04-laughlin-oes.en.md#fermions)**, at any finite particle number and cut. The count concerns nonzero eigenvalues with multiplicities.

**[Six bodies are necessary at fixed cutoff](papers/01-jain.en.md#minimality)** · Fix p and any finite relative angular momentum cutoff T. On every sufficiently large closed shell, a rotationally invariant interaction involving at most five particles that retains the projected Jain state as an eigenstate must give **all ⌊(N+2)/4⌋ singlets** the same energy. This holds even with cancellations across body orders and coefficients chosen independently at each size. With a common cutoff T ≥ 15p+3, the minimum body order is six. For T < 15p+3, even higher-body terms cannot isolate the target. [Arithmetic checks](VERIFICATION.md#a05)

**[Single quasihole at 2/5](papers/02-charged.en.md#singlehole)** · For N = 2n+1 electrons at flux 5n−1 with n ≥ 4, the local parent has **3n zero modes**. The two ordinary CF hole multiplets account for 2n+2 states. The remaining n−2 form a multiplet in which a collective exciton accompanies the hole.

**[Landau-level elimination at 2/5](papers/03-schur.en.md#kernel)** · The static Schur complement of the two-level Trugman–Kivelson interaction gives the same closed-shell state and exactly **2n+2 zero modes** in that single-hole sector. This effective interaction is long-ranged. The spectral width of its [irreducible five-body pseudopotentials](papers/03-schur.en.md#plane) stays bounded away from zero as relative angular momentum grows.

## 研究概述

我们在最低朗道能级（LLL）内，为非负有效磁通下的**整个两层 Jain 序列 ν = 2/(2p+1)** 构造了[**完全投影态的精确局域母哈密顿量**](papers/01-jain.md#parent)。在分数量子霍尔效应的复合费米子（CF）图像中，这一序列填满两条 Λ 能级，Jastrow 因子的幂次 p 取任意正整数。偶数 p 对应费米子（2/5、2/9、2/13 等），奇数 p 对应玻色子（2/3、2/7、2/11 等）。

**[唯一最密零模](papers/01-jain.md#parent)**　球面上任意闭壳层 N = 2n ≥ 4，在磁通 F = p(N−1)+n−2 时只有一个零模，即完全投影的 Jain 态。更低磁通下没有零模。在目标磁通下，[二至五体重合阶约束](papers/01-jain.md#clustering)仍留下 ⌊(N+2)/4⌋ 个旋转单态。当 N ≥ 6 时，在相对角动量 **m = 15p+3** 处再排斥[一个六体多重态](papers/01-jain.md#functional)，就能唯一选出 Jain 态。费米子 2/5 态对应 m = 33。热力学极限下是否存在正的体能隙仍待证明。

**[四个多重态与局域接触算符](papers/01-jain.md#reduction)**　2/5 只需在 (k,m) = (3,3)、(4,10)、(5,20)、(6,33) 各排斥一个多重态。[显式接触导数](papers/01-jain.md#contact)在整个 LLL 上逐项还原精简算符，正耦合下与完整模型等核。[有理数系数表](checks/contact_tables/)

**[有限球面 Laughlin 态的轨道纠缠谱计数](papers/04-laughlin-oes.md#bound)**　对任意 ν = 1/m 证明单次轨道切割的分拆数上界。**[玻色 1/2](papers/04-laughlin-oes.md#bosons) 和[费米 1/3](papers/04-laughlin-oes.md#fermions)** 在任意有限粒子数、任意切口和全部分块上达到上界。计数对象是含重数的非零本征值。

**[固定截断下六体是必要的](papers/01-jain.md#minimality)**　固定 p 和任意有限的相对角动量上限 T。在每个充分大的闭壳层上，若旋转不变的相互作用最高只到五体，且以投影 Jain 态为本征态，上述 **⌊(N+2)/4⌋ 个单态就必须全部同能**。即使不同体数的项可以相消、各尺寸的系数可以独立选取，结论仍成立。若各体数共用截断 T，则 T ≥ 15p+3 时最低体数恰为六。T < 15p+3 时，任意体数均无法唯一选出目标态。[复算说明](VERIFICATION.md#a05)

**[2/5 态的单准空穴计数](papers/02-charged.md#singlehole)**　取 N = 2n+1 个电子、磁通 5n−1，n ≥ 4。局域母哈密顿量恰有 **3n 个零模**。在两条 Λ 能级中任选一层留下一个空穴，共有 2n+2 个态。多出的 n−2 个态组成一个多重态，对应一个空穴伴随一个集体激子。

**[2/5 态的高朗道能级消元](papers/03-schur.md#kernel)**　对两条电子朗道能级上的 Trugman–Kivelson 相互作用取静态 Schur 补，闭壳层仍得到同一个 Jain 态，上述单准空穴扇区恰有 **2n+2 个零模**。消元产生了长程相互作用。即使相对角动量任意大，[不可约五体赝势](papers/03-schur.md#plane)的谱宽仍有正的下界。''',
 '## Papers · 研究稿',
 '**Four papers in English and Chinese** · [Reading guide](pdf/overview-en.pdf) · [Collected papers](pdf/FQHE-en.pdf) · [References](CITATIONS.md) · [Checks](VERIFICATION.md)',
 '**四篇中英文研究稿** · [四页导读](pdf/overview-zh.pdf) · [中文合订本](pdf/FQHE-zh.pdf) · [文献与范围](CITATIONS.md) · [复算与编译](VERIFICATION.md)']
 links=['| Paper | English PDF | 中文 PDF | Online · 在线阅读 | LaTeX |','|---|---|---|---|---|']
 for i,name in enumerate(names):
  zh,en=titles[0][i],titles[1][i]
  links.append(f"| {numerals[i]} | [{en}](pdf/{name}.en.pdf) | [{zh}](pdf/{name}.pdf) | [English](papers/{name}.en.md) · [中文](papers/{name}.md) | [EN](papers/{name}/en.tex) · [中文](papers/{name}/zh.tex) |")
 parts+=['\n'.join(links),'[Human and AI contributions · 贡献说明](AI_CONTRIBUTIONS.md) — ChatGPT contributed to the derivations and writing. These working papers are open for review. 本辑为供复核的研究稿，ChatGPT 参与了推导与写作。','## Results',
 'Each result links to the proof in both languages. C(a,b) denotes a binomial coefficient. The first four pages of each collected PDF form a clickable index. 下面每项均可跳至中英文推导。C(a,b) 表示二项式系数。合订本前四页可点击跳转。']
 for i,name in enumerate(names):
  parts.append(['### I · Two-level Jain sequence · 两层 Jain 序列','### II · Charged sectors at 2/5 · 2/5 态的带电扇区','### III · Static Schur complement · 静态 Schur 补','### IV · Laughlin orbital entanglement spectrum · Laughlin 轨道纠缠谱'][i])
  if i==0:parts.append('**[Interaction · 相互作用](papers/01-jain.md#functional)**　[English](papers/01-jain.en.md#functional)\n\nFor k = 2, 3, 4, 5 exclude m below (p−1, 3p−1, 6p, 10p+1), respectively. At k = 6 impose the following condition at m = 15p+3 with Eq. (16) defining the coefficients. 二至五体排斥上述阈值以下的所有通道。六体只在 m = 15p+3 施加下式，系数定义见式 (16)。\n\n> (3p+1)² a₁₁ + (9p³+43p²+19p+1) a₀₁ − 4(p−1)²(2p+1) a₀₀ = 0')
  if i==1:parts.extend([
   'Start with N = 2n electrons at flux F₀ = 5n−4. We can [recover the CF amplitudes](papers/02-charged.en.md#inversion) in the lowest quasihole and quasiparticle branches even when several flux quanta are added or removed, within the ranges in B02. Adding one quantum creates two quasiholes. For n ≥ 4, any [fixed positive local terms](papers/02-charged.en.md#support) that individually annihilate every sufficiently large closed shell must retain extra zero modes beyond the entire two-level CF image.',
   '从 N = 2n 个电子、磁通 F₀ = 5n−4 的闭壳层出发。在 B02 给出的范围内，即使增减多个磁通量子，仍能从最低准空穴和准粒子分支的电子态[反推出 CF 振幅](papers/02-charged.md#inversion)。增加一个磁通量子产生两个准空穴。当 n ≥ 4 时，只要[固定的局域正项](papers/02-charged.md#support)逐项湮灭所有充分大的闭壳层 Jain 态，在全部两层 CF 投影像之外就必然还有额外零模。',
   '**B03** counts the single-hole zero modes of the six-body model exactly. **C01** gives a two-hole lower bound for the broader class of local interactions. B03 精确计数六体模型的单准空穴零模，C01 给出更一般的局域相互作用下双准空穴零模数的下界。'])
  if i==2:parts.extend([
   'The kernel identity in D02 holds for every finite-dimensional positive semidefinite Hamiltonian. The physical two-level CF identification assumes F−2(N−1) ≥ 0. The counts at 2/5 and the long-range effects in D03–D04 concern the specific two-level Trugman–Kivelson interaction.',
   'D02 的零模恒等式适用于任意有限维正半定哈密顿量。解释为两个物理 CF 能级时取 F−2(N−1) ≥ 0。2/5 态的零模计数和 D03、D04 的长程效应则来自对两条简并朗道能级上指定的 Trugman–Kivelson 相互作用做静态消元。'])
  if i==3:parts.extend([oes_intro[1],oes_intro[0],oes_formula,'Equality holds at m = 2 and 3. The result counts orbital entanglement levels and gives no estimate of their spacings. 这里 m = 2、3 时逐块取等号，未估计能级间距。'])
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
        overview(titles)


if __name__ == '__main__':
    main()
