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
catalog = json.loads((base/'checks/papers.json').read_text('utf8'))
names = [row[0] for row in catalog]
numerals = [row[1] for row in catalog]
rows=(base/'checks/results.txt').read_text('utf8').splitlines()
results={k:(anchor,[zh,en],rows[j+1:j+3]) for j in range(0,len(rows),3)
         for k,anchor,zh,en in [rows[j].split('|')]}
def ids(i):
 return catalog[i][2].split()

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


def entry_link(page, target, i, chapter, offset=0, draw=False):
    # The top of the physical summary opens the body of that paper.
    page.insert_link({'kind': pdf.LINK_GOTO, 'from': pdf.Rect(55, 61, 540, 194),
                      'page': target, 'to': pdf.Point(0, 0)})


    # Keep the code strip outside the physics narrative. In the collection
    # the opening pages are copied without links and get new destinations.
    if draw:
        if any(r[3] > 682 and r[1] < 723 for r in page.get_text('blocks')):
            raise ValueError('The physical summary overlaps its proof links')
        page.draw_line((65, 688), (530, 688), width=0.5, color=(0.66, 0.80, 0.80))
        page.insert_text((65, 707), 'PROOFS', fontsize=8, fontname='hebo', color=(0.10, 0.20, 0.31))
    for pos,k in enumerate(ids(i)):
        x = 117 + pos * min(44, 416 / len(ids(i)))
        if draw:
            page.insert_text((x, 707), k, fontsize=9, fontname='hebo', color=(0, 0.4, 0.37))
        page.insert_link({'kind': pdf.LINK_GOTO, 'from': pdf.Rect(x-3, 694, x+23, 713),
                          'page': offset+chapter[results[k][0]]-1, 'to': pdf.Point(0, 0)})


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
            raise ValueError(f'{stem}: the physical summary must fit on the first page')
        entry_link(d[0], 1, i, chapter, draw=True)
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
            entry_link(volume[i], offset+1, i, chapter, offset)
            for j in range(offset+1, len(volume)):
                volume[j].insert_link({'kind': pdf.LINK_GOTO, 'from': pdf.Rect(60, 27, 165, 61),
                                       'page': i, 'to': pdf.Point(0, 0)})
        volume.set_toc(contents)
        volume.set_metadata({'title': 'FQHE Research · ' + ['中文合订本', 'Collected papers'][en]})
        volume.save(output / f'FQHE-{lang}.pdf', garbage=4, deflate=True)


def web(i,en,stem,title,d,chapter,chapters):
    lang = ['zh', 'en'][en]
    alt = names[i] + ('' if en else '.en')
    nav = (f"[Overview](../README.md) · [{'中文' if en else 'English'}]({alt}.md) · "
           f"[PDF](../pdf/{stem}.pdf) · [LaTeX]({names[i]}/{lang}.tex) · [Index](../RESULTS.md)")
    parts = ['# '+title, nav, credit, catalog[i][4][en]]
    if i == 0:
        parts.extend([['在 2/5，新增的六体投影是相对角动量 33 下的一条线性约束。系数的定义见式 (I.3)。',
                       'At 2/5 the additional six-body projection imposes one linear constraint at relative angular momentum 33. See (I.3) for the coefficients.'][en],
                      '> 49 a₁₁ + 283 a₀₁ − 20 a₀₀ = 0'])
    # Keep the physical introduction first. A result always links to the proof, even across reordering.
    parts.append(' · '.join(f'[{k}](#{results[k][0].lower()})' for k in ids(i)))
    detail = ['精确命题、适用范围与证明入口','Statements, scope and proof links'][en]
    parts.append(f'<details><summary>{detail}</summary>')
    for k in ids(i):
        a,t,b = results[k]
        parts.append(f"**[{k} · {t[en]}](#{a.lower()})**\n\n{b[en]}")
    parts.append('</details>')
    dest = base/'pages'/stem
    dest.mkdir(exist_ok=True, parents=True)
    expected = set()
    for j in range(2, len(d)+1):
        for (a,n),(_,t,_) in zip(chapter.items(),chapters):
            if j == n:
                parts.extend(['## '+a, '**'+t+'**'])
        pix = d[j-1].get_pixmap(matrix=pdf.Matrix(2.4,2.4),colorspace=pdf.csGRAY)
        im = Image.frombytes('L',(pix.width,pix.height),pix.samples)
        fn = f'{j:02}.png'
        expected.add(fn)
        im.quantize(colors=32,dither=Image.Dither.NONE).save(dest/fn,compress_level=6)
        label = ('Page ' if en else '第 ')+str(j)+('' if en else ' 页')
        parts.append(f'![{label}](../pages/{stem}/{fn})')
        if j%4 == 0 and j < len(d):
            parts.append(nav)
    for p in dest.glob('*.png'):
        if p.name not in expected and p.stem.isdecimal():
            p.unlink()
    parts.append(nav)
    (papers/(stem+'.md')).write_text('\n\n'.join(parts)+'\n','utf8')
    print(stem, len(d), 'pages', flush=True)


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
    parts = ['# FQHE Research · 分数量子霍尔研究', credit,
             '[English guide](pdf/overview-en.pdf) · [中文导读](pdf/overview-zh.pdf) · '
             '[Collected papers](pdf/FQHE-en.pdf) · [中文合订本](pdf/FQHE-zh.pdf) · '
             '[Results by ID · 按编号查证明](RESULTS.md)',
             '''## Overview

An exact local parent Hamiltonian for **fully projected two-level Jain states** in the lowest Landau level selects a unique densest zero mode on the sphere. The construction covers the positive Jain sequence **ν = 2/(2p+1)** at nonnegative effective flux. Even p gives fermions (2/5, 2/9, …) and odd p gives bosons (2/3, 2/7, …). At 2/5 a single six-electron condition at relative angular momentum 33 resolves the degeneracy left by the lower-body terms.

Increasing the flux exposes extra zero modes. We count their composite-fermion content, identify what local interactions can select after projection and compute transport for pinned holes. Entanglement cuts distinguish the edge count of a chosen state from the full edge space of its Hamiltonian. The gap bounds refer to two deformed six-body endpoints. **The bulk gap at the physical Jain coupling remains open.**

## 研究概述

在最低朗道能级内，我们构造了**完全投影的两层 Jain 态的精确局域母哈密顿量**。球面上它给出唯一最密零模，覆盖非负有效磁通下整个正向序列 **ν = 2/(2p+1)**。偶数 p 给费米子（2/5、2/9 等），奇数 p 给玻色子（2/3、2/7 等）。在 2/5，相对角动量 33 下的一个六电子条件恰好解除低体项留下的简并。

增加磁通会产生额外零模。我们给出它们的复合费米子构型，研究完全投影后局域相互作用能选出哪些态，并计算钉扎空穴的电荷输运。在同一模型里，切割一个球面态得到的纠缠秩可以小于圆盘边缘零模数。闭隙上界适用于形变后的两个六体端点。**物理 Jain 点的体能隙仍未确定。**''',
             '## Papers · 研究稿',
             '[Research roles · 研究分工](AI_CONTRIBUTIONS.md) · [References · 文献与范围](CITATIONS.md) · '
             '[Reproduction · 复算与编译](VERIFICATION.md) · [Lean 4](lean/COVERAGE.md)']
    table = ['| Paper | English PDF | 中文 PDF | Online · 在线阅读 | LaTeX |','|---|---|---|---|---|']
    for i,name in enumerate(names):
        zh,en = titles[0][i],titles[1][i]
        table.append(f"| {numerals[i]} | [{en}](pdf/{name}.en.pdf) | [{zh}](pdf/{name}.pdf) | [English](papers/{name}.en.md) · [中文](papers/{name}.md) | [EN](papers/{name}/en.tex) · [中文](papers/{name}/zh.tex) |")
    parts.append('\n'.join(table))
    parts.extend(['## Physical results · 物理结论',
                  'In Papers IV–VII, p is even and D = 2p+1. The parameter t changes a six-electron interaction. The Jain value is t = 3+1/p. The value t = 2/3 labels a coupling.\n\n第四至七篇固定正偶数 p，D = 2p+1。参数 t 控制六体相互作用，Jain 点为 t = 3+1/p。文中的 t = 2/3 是耦合参数，与填充率分开记。'])
    index = ['# Results · 成果索引',
             '[Overview · 总览](README.md) · [Verification · 复算](VERIFICATION.md) · [Lean](lean/COVERAGE.md)',
             f'{len(results)} indexed statements in eight papers. Each ID follows the result across revisions. The two titles link to the corresponding derivations.\n\n八篇稿件按物理问题组织，共 {len(results)} 项。编号跟随结论，点击中英文标题可跳至相应论证。有限体系的计算不能替代一般命题。']
    for i,(name,num,_,topic,summary) in enumerate(catalog):
        heading = f'{num} · {topic[1]} · {topic[0]}'
        parts.extend(['### '+heading, summary[1], summary[0]])
        if i == 1:
            parts.append('''| Sphere · 球面 | Lowest CF branch · 最低分支 | Two-level image · 两层像 | Local kernel · 局域核 |
|---|---:|---:|---:|
| [One hole · 单空穴](papers/02-charged.en.md#singlehole), N = 2n+1, n ≥ 4 | n+2 | 2n+2 | 3n |
| [Two holes · 双空穴](papers/02-charged.md#eightcf), N = 8, p = 2 | 15 | 45 | 60 |
| [Two holes · 双空穴](papers/02-charged.en.md#twoholes), N = 2n, n ≥ 8 | C(n+2,2) | C(2n+2,2) | (9n²−11n+8)/2 |''')
        parts.append(f'[Read · 阅读](papers/{name}.md) · [English](papers/{name}.en.md) · [Proofs · 命题与证明](RESULTS.md#{ids(i)[0].lower()})')
        index.append('## '+heading)
        for k in ids(i):
            a,t,b = results[k]
            index.append('### '+k)
            for en in (1,0):
                stem = name + ('.en' if en else '')
                index.append(f'**[{t[en]}](papers/{stem}.md#{a.lower()})**\n\n{b[en]}')
            if k in lean_results:
                index.append(f'[Lean 4 · {k}](lean/COVERAGE.md#{k.lower()})')
    parts.extend(['## Lean 4', lean_coverage(),
                  'Manuscripts and proofs are research material. ChatGPT assisted with derivation and writing. [Roles and limits](AI_CONTRIBUTIONS.md) · [核验边界](VERIFICATION.md#scope-of-checks)'])
    (base/'RESULTS.md').write_text('\n\n'.join(index)+'\n','utf8')
    (base/'README.md').write_text('\n\n'.join(parts)+'\n','utf8')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('papers', nargs='*', metavar='PAPER', help='default: all of ' + ', '.join(names))
    parser.add_argument('--lang', choices=['zh', 'en'], help='default: build both languages')
    args = parser.parse_args()
    unknown = set(args.papers) - set(names)
    if unknown:
        parser.error('unknown paper: ' + ', '.join(sorted(unknown)))
    assigned = [key for i in range(len(names)) for key in ids(i)]
    if len(results)*3 != len(rows) or sorted(assigned) != sorted(results) or not lean_results.keys() <= results.keys():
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
