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
import sys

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
# Some results are stated in the physical discussion and proved in another section.
proof_sections = json.loads((base/'checks/proof_sections.json').read_text('utf8'))
def proof_key(k):
    return proof_sections.get(k, results[k][0])

def ids(i):
 return catalog[i][2].split()

jk_locations = json.loads((base/'checks/jk/locations.json').read_text('utf8'))


def check_locations():
    series = {f'JK{n:02}' for n in range(1,19)}
    if set(jk_locations) != series or series != {k for k in results if k.startswith('JK')}:
        raise ValueError('Check the JK index against the two language editions')
    seen = set()
    for k, spec in jk_locations.items():
        i = names.index(spec['paper'])
        if k not in ids(i) or spec['body'] != results[k][0] or spec['proof'] != proof_key(k):
            raise ValueError(f'{k}: inconsistent locations')
        if not spec['locations'] or seen.intersection(spec['locations']):
            raise ValueError(f'{k}: no source location or duplicate source')
        seen.update(spec['locations'])
    if len(seen) != 57:
        raise ValueError('The 18 projection statements must account for all 57 source records')


def proof_pages(src, work):
    records = {key: spec['locations'] for key, spec in jk_locations.items()
               if spec['paper'] == src.parent.name}
    if not records:
        return {}
    aux = (work / src.with_suffix('.aux').name).read_text('utf8')
    out = {}
    for k, group in records.items():
        out[k] = {}
        for ref, key in group.items():
            prefix = r'\newlabel{' + key + '}'
            hits = [line for line in aux.splitlines() if line.startswith(prefix)]
            if len(hits) != 1:
                raise ValueError(f'{src}: missing or repeated label {key}')
            fields = hits[0][len(prefix):].lstrip()
            match = re.search(r'\}\{(\d+)\}(?=[{}])', fields)
            if not match:
                raise ValueError(f'{src}: no page in {hits[0][:130]}')
            out[k][ref] = {'label': key, 'page': int(match[1])}
    return out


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
        return src.read_bytes(), (work / src.with_suffix('.pdf').name).read_bytes(), proof_pages(src, work)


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
    # Reserve enough space for four-character IDs on the longest cover.
    weights = [1.3 if len(k) > 3 else 1 for k in ids(i)]
    step = min(44, 416 / sum(weights))
    x = 117
    for k, weight in zip(ids(i), weights):
        width = step * weight
        font_size = min(9, (width - 3) / pdf.get_text_length(k, fontname='hebo', fontsize=1))
        if font_size < 7:
            raise ValueError('Proof strip needs a second row')
        if draw:
            page.insert_text((x, 707), k, fontsize=font_size, fontname='hebo', color=(0, 0.4, 0.37))
        page.insert_link({'kind': pdf.LINK_GOTO, 'from': pdf.Rect(x-2, 694, x+min(28 if len(k)>3 else 21, width-3), 713),
                          'page': offset+chapter[proof_key(k)]-1, 'to': pdf.Point(0, 0)})
        x += width


def publish(i, en, source, raw, locations):
    lang = ['zh', 'en'][en]
    stem = names[i] + ('.en' if en else '')
    with pdf.open(stream=raw, filetype='pdf') as d:
        title = d.metadata['title']
        anchors = re.findall(r'^\\papersection\{(\w+)\}', source.decode('utf8'), re.M)
        chapters = d.get_toc()
        if title != catalog[i][3][en]:
            raise ValueError(f'{stem}: align the title in checks/papers.json with the PDF metadata')
        if (not title or not anchors or anchors[-1] != 'Credits' or
                len(anchors) != len(set(anchors)) or len(anchors) != len(chapters)):
            raise ValueError(f'{stem}: check paper title, section keys and PDF bookmarks')
        chapter = {a: n for a, (_, _, n) in zip(anchors[:-1], chapters)}
        missing = {a for key in ids(i) for a in (results[key][0], proof_key(key))} - chapter.keys()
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
        if locations:
            if any(not 2 <= obj['page'] <= len(d) for group in locations.values() for obj in group.values()):
                raise ValueError(f'{stem}: out-of-range label')
            info['locations'] = locations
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
    if any(k in new_ids for k in ids(i)):
        parts.append('[Technical supplement · 技术附录](../supplement/README.md) · [Review scope · 审查范围](../supplement/REVIEW.md)')
    else:
        parts.append('[Review scope · 审查范围](../supplement/REVIEW.md)')
    if any(k in jk_locations for k in ids(i)):
        parts.append('[Jain–Kamilla and hard-core projection · 投影方法与母模型](../JK.md)')
    if i == 0:
        parts.extend([['在 2/5，新增的六体投影是相对角动量 33 下的一条线性约束。系数的定义见式 (I.3)。',
                       'At 2/5 the additional six-body projection imposes one linear constraint at relative angular momentum 33. See (I.3) for the coefficients.'][en],
                      '> 49 a₁₁ + 283 a₀₁ − 20 a₀₀ = 0'])
    # Keep the physical introduction first. A result always links to the proof, even across reordering.
    parts.append(['证明入口　','Proofs　'][en] + ' · '.join(f'[{k}](#{proof_key(k).lower()})' for k in ids(i)))
    detail = ['精确命题、适用范围与证明入口','Statements, scope and proof links'][en]
    parts.append(f'<details><summary>{detail}</summary>')
    for k in ids(i):
        a,t,b = results[k]
        label = ['证明', 'Proof'][en]
        extra = f' · [{label}](#{proof_key(k).lower()})' if a != proof_key(k) else ''
        parts.append(f"**[{k} · {t[en]}](#{a.lower()})**{extra}\n\n{b[en]}")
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
 'A05': 'p ≥ 1, fixed T, sufficiently large N = 2n',
 'A06': 'p ≥ 1, all fluxes. Minimum for N = 2,…,6 at N<sub>φ</sub> ≥ 5p+1',
 'A07': 'p ≥ 1, all fluxes. Spectral example at p = 2, N = 4, N<sub>φ</sub> = 6',
 'A08': 'N = 2n ≥ 4, p ≥ 1',
 'A09': 'p ≥ 1, N = 2n ≥ 4. Extra flux h for n ≥ 4+5h',
 'A10': 'even p ≥ 2, limsup T<sub>N</sub>/N &lt; 1/2',
 'B01': 'p ≥ 1, N<sub>φ</sub><sup>∗</sup> ≥ 0, N ≥ N<sub>φ</sub><sup>∗</sup>+4',
 'B02': 'p ≥ 1, N = 2n, n ≥ 2. +d for 1 ≤ d ≤ n+1, −d for 1 ≤ d ≤ n/3',
 'B03': 'p ≥ 1, N = 2n+1, n ≥ 4, N<sub>φ</sub> = (2p+1)n−1',
 'B04': 'p ≥ 1, N = 2n+1, n ≥ 2, N<sub>φ</sub> = (2p+1)n−2',
 'B05': 'p ≥ 1, N = 2n ≥ 8, N<sub>φ</sub> = p(2n−1)+n−1',
 'B06': 'p ≥ 1, N = 7 at 6p+2 or N = 8 at 7p+3',
 'B09': 'N = 8, p = 2, N<sub>φ</sub> = 17. Exact finite shell · 固定球面体系',
 'C01': 'p ≥ 1, two holes for n ≥ 4, or fixed hole number',
 'C02': 'p ≥ 1, fixed cutoffs and one algebraic branch, sufficiently large n',
 'D01': 'p ≥ 1, N<sub>φ</sub> ≥ 1 on the sphere, TK weights at p = 2',
 'D02': 'p ≥ 1, m = N<sub>φ</sub><sup>∗</sup> ≥ 0. Rank for N ≥ m+4',
 'D03': 'N = 5, p ≥ 1, V<sub>p−1</sub> = 1',
 'D04': 'Plane · 平面, five particles for p ≥ 1, four for p ≥ 3. TK at p = 2, M ≥ 200',
 'D05': 'Plane · 平面, p ≥ 1, M → ∞ at fixed body order',
 'D06': 'Plane · 平面, p ≥ 3, M = 2n or 2n+1, n → ∞',
 'E01': 'm ≥ 1, A+B = m(N−1)+1',
 'E02': 'm = 2, A+B = 2(N−1)+1, d ∈ ℤ',
 'E03': 'm = 3, A+B = 3(N−1)+1, d ∈ ℤ',
 'E04': 'm = 2r−1 ≥ 3, 2 ≤ ℓ ≤ N−1',
 'E05': 'm = 2r−1 ≥ 3, 2 ≤ ℓ ≤ N−1',
 'F05': 'Even p ≥ 2. Fixed polar window ℓ, sufficiently large sphere, then ℓ → ∞',
 'H01': 'N = 2n ≥ 6, even p ≥ 2, t ∈ ℂ ∪ {∞}',
 'H03': 'Disk · 圆盘, even p ≥ 2, finite t ≠ 0, m &gt; 4j+2+5⌊1+√(1+4j)⌋',
 'H04': 'even p ≥ 2, N = 4j+2 ≥ 10, t = 2/3, positive couplings',
 'JK01': 'N = 2n ≥ 6, even p ≥ 2. Integer q ≥ 1, then q → ∞ at fixed N',
 'JK02': 'N = 2n ≥ 6, even p ≥ 2, 3 ≤ t ≤ 4, positive penalties',
 'JK04': 'Even p ≥ 2, 3 ≤ t ≤ 4, all fluxes and particle numbers · 全磁通与全粒子数',
}

def check_lean_coverage():
    # Require agreement between the default target, the public audit and the guide.
    src = base / 'lean'
    root = (src / 'FQHEResearch.lean').read_text('utf8')
    targets = re.findall(r'(?m)^import FQHEResearch\.Results\.(\w+)\s*$', root)
    checks = (src / 'Audit.lean').read_text('utf8')
    exports = set(re.findall(r'``FQHEResearch\.Results\.(\w+)\.', checks))
    guide = (src / 'COVERAGE.md').read_text('utf8')
    if sorted(targets) != sorted(lean_results) or exports != set(lean_results):
        raise ValueError('Lean imports, exported declarations and result list disagree')
    for key in targets:
        if not (src / 'FQHEResearch' / 'Results' / (key + '.lean')).is_file():
            raise ValueError('Missing Lean result module ' + key)
        if 'FQHEResearch/Results/' + key + '.lean' not in guide:
            raise ValueError('Incomplete Lean coverage table for ' + key)
    # The audit checks Lean names. Also check that each public name has a
    # source link to the right line in the reader's table for the same ID.
    checked = re.findall(r'\x60\x60FQHEResearch\.Results\.(\w+)\.([\w.\x27]+)', checks)
    sections = re.split(r'(?m)^## ([A-Z]+\d\d)\s*$', guide)
    if sections[1::2] != sorted(targets):
        raise ValueError('Missing or out-of-order Lean coverage section')
    files = {}
    for key, body in zip(sections[1::2], sections[2::2]):
        rows = re.findall(r'(?m)^\| [^|\n]+ \| \x60([^\x60]+)\x60 \| \[[^]\n]+\]\((FQHEResearch/[\w./]+\.lean)#L(\d+)\) \|$', body)
        public = [name.split('.')[-1] for owner, name in checked if owner == key]
        if not public or sorted(public) != sorted(name.split('.')[-1] for name, _, _ in rows):
            raise ValueError('Missing or extra public declaration in ' + key)
        for name, path, line in rows:
            if path not in files:
                files[path] = (src / path).read_text('utf8').splitlines()
            n = int(line)
            if not 1 <= n <= len(files[path]) or name.split('.')[-1] not in files[path][n-1]:
                raise ValueError(f'{key}: stale link for {name} in {path} at {line}')
    if f'{len(targets)} of the {len(results)} [indexed results]' not in guide:
        raise ValueError('Lean coverage counts are stale')


def lean_coverage():
 count, total = len(lean_results), len(results)
 intro = (f'**[Lean 4](lean/COVERAGE.md)** · This repository includes complete Lean proofs for **{count} of {total} results**. '
          f'本仓库列出的 **{total} 项成果**中，以下 **{count} 项**有完整的 Lean 证明。')
 table = ['| ID | Result | 结论 | Scope · 适用范围 |', '|---|---|---|---|']
 for key, scope in lean_results.items():
  zh, en = results[key][1]
  table.append(f'| [{key}](lean/COVERAGE.md#{key.lower()}) | {en} | {zh} | {scope} |')
 return intro + '\n\n' + '\n'.join(table)

new_ids = set('K01 K02 K03 K04 K05 B10 L01 L02 L03 L04 M01 M02 M03 M04 F08 I05 I06 N01 N02 N03 N04 N05'.split()) | set(jk_locations)

def overview(titles):
    parts = ['# FQHE Research · 分数量子霍尔研究', credit,
             '[English guide](pdf/overview-en.pdf) · [中文导读](pdf/overview-zh.pdf) · '
             '[Collected papers](pdf/FQHE-en.pdf) · [中文合订本](pdf/FQHE-zh.pdf) · '
             '[Results by ID · 按编号查证明](RESULTS.md) · [JK & HC · 投影与母模型](JK.md)',
             f'**{len(names)} bilingual papers · {len(results)} results · [Lean 4 proofs for {len(lean_results)} results](lean/COVERAGE.md)**\n\n'
             f'**中英双语研究稿 {len(names)} 篇 · 共 {len(results)} 项结论 · [其中 {len(lean_results)} 项有完整 Lean 证明](lean/COVERAGE.md)**',
             '''## Overview

**Exact local parent Hamiltonians for fully projected Jain states.** On the sphere the [two-level sequence](RESULTS.md#a01) at **ν = 2/(2p+1)**, including **2/5**, has a unique densest zero mode for every integer p ≥ 1. Six-body interactions suffice and are minimal. For the [three-level sequence](RESULTS.md#k01) at **ν = 3/(3p+1)** the minimum is ten at **3/7** and six for **p ≥ 3**. These minima apply on sufficiently large closed shells with a uniform finite relative angular momentum cutoff and the same rotational scalar on every group of a given size. At [bosonic 3/4](RESULTS.md#k04) the lower bound concerns the specified determinant family only.

**How local terms distinguish different projections.** At ν = 2/(2p+1) with positive even p, [Jain–Kamilla (JK), full and one-factor hard-core (HC) projection](JK.md) have the same two- through five-electron constraints. A single six-body multiplet at M = 15p+3 selects a unique densest state at each point of a continuous family. Separate fixed points have exponentially small overlap in the thermodynamic limit. At [3/7](RESULTS.md#jk12), requiring a pole-free state in the specified two-parameter prescription leaves only three choices. More general continuous paths exist.

**Degeneracy and gap bounds on the 3/7 torus.** For N = 3n with n ≥ 4, [three contact Hamiltonians](RESULTS.md#n01) each have **77 zero modes**. The seven Jain states and the full kernel have the same mean Chern response. A [local three-electron measurement](RESULTS.md#n02) distinguishes the seven from their orthogonal complement. At fixed shape, magnetic length and coupling strengths, the [first positive energy](RESULTS.md#n03) above all 77 modes is at most **C/N²** for the ten-body and combined nine- and ten-body models. An [added thirteen-body channel](RESULTS.md#n05) selects the seven at fixed shape on sufficiently large shells. The gap of that modified model and the gap at the physical two-level Jain point remain open.

## 研究概述

**完全投影 Jain 态的精确局域母哈密顿量。** 在球面上，[两层序列](RESULTS.md#a01) **ν = 2/(2p+1)** 对每个正整数 p 都有唯一最密零模，包含 **2/5**。选出该态所需的最小体数是六。[三层序列](RESULTS.md#k01) **ν = 3/(3p+1)** 在 **3/7** 需要十体，**p ≥ 3** 时降至六体。这些最小体数结论适用于充分大的闭壳，要求相对角动量截断统一有限，同一体数的各组施加相同的旋转标量相互作用。[玻色 3/4](RESULTS.md#k04) 的必要性结论限于指定的行列式切片族。

**局域相互作用如何区分投影。** 在正偶数 p 的 ν = 2/(2p+1) 序列上，[Jain–Kamilla（JK）、完全投影和单幂硬核投影（HC）](JK.md)共用二至五体约束。改变 M = 15p+3 的一个六体多重态，就能沿连续曲线逐点选出唯一最密零模。曲线上不同固定点的重叠振幅随粒子数指数衰减。[3/7](RESULTS.md#jk12) 在指定的双参数投影下只有三个无极点的选择，放宽投影规则仍有连续路径。

**3/7 环面上的简并与能隙。** 取 N = 3n、n ≥ 4，[三种接触模型](RESULTS.md#n01)各有 **77 个零模**。其中的 Jain 七维与完整核有相同的平均陈响应。[局域三电子测量](RESULTS.md#n02)可区分这七维与其在核内的正交补。固定环面形状、磁长和耦合强度，十体模型及九加十体模型在全部 77 个零模以上的[第一正能量](RESULTS.md#n03)至多为 **C/N²**。固定形状下，[加入十三体通道](RESULTS.md#n05)可在充分大的闭壳上选出 Jain 七维。修正模型的能隙和两层物理 Jain 点的能隙均未确定。''',
             '[Derivations · 技术附录](supplement/README.md) · [Finite checks · 有限矩阵复算](supplement/CHECKS.md) · '
             '[Internal review and scope · 交叉审查及适用范围](supplement/REVIEW.md)']
    topics = [('Exact parents and minimum interaction order · 母哈密顿量与最小体数', (0,1)),
              ('Charged sectors, locality and entanglement · 激发、局域性与纠缠', (2,3,4)),
              ('Response, degeneracy and gaps · 响应、简并与能隙', (5,6,7,8)),
              ('Laughlin states · Laughlin 态', (9,)),
              ('Jain–Kamilla and hard-core projection · JK 与单幂硬核投影', (10,11))]
    guide = ['| Physics · 物理主题 | English | 中文 |','|---|---|---|']
    for label, group in topics:
        links = [' · '.join(f'[{numerals[i]}](papers/{names[i]}{suffix}.md)' for i in group) for suffix in ('.en','')]
        guide.append(f'| {label} | {links[0]} | {links[1]} |')
    parts.extend(['\n'.join(guide),
             '## Papers · 研究稿',
             '[Research roles · 研究分工](AI_CONTRIBUTIONS.md) · [References · 文献与范围](CITATIONS.md) · '
             '[Reproduction · 复算与编译](VERIFICATION.md) · [Lean 4](lean/COVERAGE.md)'])
    table = ['| Paper | English PDF | 中文 PDF | Online · 在线阅读 | LaTeX |','|---|---|---|---|---|']
    for i,name in enumerate(names):
        zh,en = titles[0][i],titles[1][i]
        table.append(f"| {numerals[i]} | [{en}](pdf/{name}.en.pdf) | [{zh}](pdf/{name}.pdf) | [English](papers/{name}.en.md) · [中文](papers/{name}.md) | [EN](papers/{name}/en.tex) · [中文](papers/{name}/zh.tex) |")
    parts.append('\n'.join(table))
    parts.extend(['## Physical results · 物理结论',
                  'Nφ counts flux quanta and Nφ<sup>∗</sup> denotes effective flux. On the sphere Nφ = 2Q. For k particles with total orbital angular momentum J the relative angular momentum is M = kQ − J. A magnetic component is written Jz or Mz. The exponent p is the power of the Jastrow factor. For positive even p, the two-level six-body parameter t takes the values 3, 3+1/p and 4 for JK, full projection and one-factor HC respectively. A value t = 2/3 denotes a coupling. Roman numerals give reading order. File names preserve existing links.\n\nNφ 是磁通量子数，Nφ<sup>∗</sup> 是有效磁通。球面上 Nφ = 2Q，k 粒子组的总轨道角动量为 J，相对角动量为 M = kQ − J，磁量子数写作 Jz 或 Mz。p 为 Jastrow 实际指数。p 为正偶数时，两层六体参数 t 在 JK、完全投影、单幂 HC 三点依次取 3、3+1/p、4，t = 2/3 表示耦合。罗马数字给出阅读次序，原文件名保留以维持链接。'])
    index = ['# Results · 成果索引',
             '[Overview · 总览](README.md) · [Verification · 复算](VERIFICATION.md) · [Review · 审查记录](supplement/REVIEW.md) · [Lean](lean/COVERAGE.md)',
             f'{len(results)} indexed statements in {len(names)} papers. Each ID follows the result across revisions. Follow a title to the statement. A separate proof link appears when the argument starts in a different section.\n\n{len(names)} 篇稿件按物理问题组织，共 {len(results)} 项。编号跟随结论，标题直达原文。若命题与证明分节，另列证明入口。有限体系的计算不能替代一般命题。']
    for i,(name,num,_,topic,summary) in enumerate(catalog):
        heading = f'{num} · {topic[1]} · {topic[0]}'
        parts.extend(['### '+heading, summary[1], summary[0]])
        if name == '02-charged':
            parts.append('''| Sphere · 球面 | Lowest CF branch · 最低分支 | Two-level image · 两层像 | Local kernel · 局域核 |
|---|---:|---:|---:|
| [One hole · 单空穴](papers/02-charged.en.md#singlehole), N = 2n+1, n ≥ 4 | n+2 | 2n+2 | 3n |
| [Two holes · 双空穴](papers/02-charged.en.md#twoholes), N = 2n, n ≥ 8 | C(n+2,2) | C(2n+2,2) | (9n²−11n+8)/2 |''')
        parts.append(f'[Read · 阅读](papers/{name}.md) · [English](papers/{name}.en.md) · [Proofs · 命题与证明](RESULTS.md#{ids(i)[0].lower()})')
        index.append('## '+heading)
        for k in ids(i):
            a,t,b = results[k]
            index.append('### '+k)
            for en in (1,0):
                stem = name + ('.en' if en else '')
                label = ['证明', 'Proof'][en]
                extra = f' · [{label}](papers/{stem}.md#{proof_key(k).lower()})' if a != proof_key(k) else ''
                index.append(f'**[{t[en]}](papers/{stem}.md#{a.lower()})**{extra}\n\n{b[en]}')
            if k in new_ids:
                index.append(f'[Derivation and certificates · 技术附录](supplement/README.md#{k.lower()})')
            if k in lean_results:
                index.append(f'[Lean 4 · {k}](lean/COVERAGE.md#{k.lower()})')
    parts.extend(['## Lean 4', lean_coverage(),
                  'Manuscripts and proofs are research material. ChatGPT assisted with derivation and writing. [Roles and limits](AI_CONTRIBUTIONS.md) · [核验边界](VERIFICATION.md#scope-of-checks)'])
    (base/'RESULTS.md').write_text('\n\n'.join(index)+'\n','utf8',newline='\n')
    (base/'README.md').write_text('\n\n'.join(parts)+'\n','utf8',newline='\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('papers', nargs='*', metavar='PAPER', help='default: all of ' + ', '.join(names))
    parser.add_argument('--lang', choices=['zh', 'en'], help='default: build both languages')
    args = parser.parse_args()
    unknown = set(args.papers) - set(names)
    if unknown:
        parser.error('unknown paper: ' + ', '.join(sorted(unknown)))
    check_locations()
    check_lean_coverage()
    assigned = [key for i in range(len(names)) for key in ids(i)]
    if not proof_sections.keys() <= results.keys() or len(results)*3 != len(rows) or sorted(assigned) != sorted(results) or not lean_results.keys() <= results.keys():
        raise ValueError('Malformed, duplicate or unassigned entry in checks/results.txt')
    proof_map = (base / 'supplement/README.md').read_text(encoding='utf8')
    if not new_ids <= set(results) or any('### '+k+'\n' not in proof_map for k in new_ids):
        raise ValueError('Missing supplement entry')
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
        subprocess.run([sys.executable, '-B', str(base / 'checks/jk/index.py')], check=True)
        subprocess.run([sys.executable, '-B', str(base / 'supplement/refresh_reader.py')], check=True)


if __name__ == '__main__':
    main()
