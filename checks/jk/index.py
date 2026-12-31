"""Build the bilingual projection guide from the result and proof registers."""
from pathlib import Path
import json
import re

repo = Path(__file__).resolve().parents[2]
checks = repo / 'checks'
loc = json.loads((checks / 'jk/locations.json').read_text('utf8'))
data = (checks / 'results.txt').read_text('utf8').splitlines()
items = {}
for i in range(0, len(data), 3):
    code, anchor, zh, en = data[i].split('|')
    if code in loc:
        assert anchor == loc[code]['body']
        items[code] = ([zh, en], data[i+1:i+3])

imports = (repo / 'lean/FQHEResearch.lean').read_text('utf8')
formal = sorted(set(re.findall(r'(?m)^import FQHEResearch\.Results\.(JK\d+)$', imports)))
if not set(formal) <= set(items):
    raise ValueError('Unindexed Lean projection result')
guide = [
    '# Jain–Kamilla and hard-core projection · JK 与单幂硬核投影',
    '[Overview · 总览](README.md) · [All results · 成果索引](RESULTS.md) · '
    '[Proofs · 证明](supplement/README.md#jk01) · '
    '[Exact local calculations · 局部复算](checks/jk/README.md) · '
    '[Review · 复核范围](supplement/REVIEW.md)',
    'For fully polarized electrons at positive effective field, projecting each column of a '
    'composite-fermion determinant changes the relative amplitudes when electrons meet. '
    'With two filled Λ levels, one six-electron interaction detects the difference. '
    'The links below lead to the physical statement and its proof in each language.',
    '对正向有效磁场下的自旋极化电子，逐列投影会改变电子靠近时的相对振幅。'
    '填满两条复合费米子 Λ 能级时，一个六体相互作用就能分辨这种差异。'
    '下表按物理问题列出正文与证明。',
    '| Paper | English | 中文 | IDs |',
    '|---|---|---|---|'
]
sections = [
    ('XI', 'jk-two', 1, 8, 'Two filled levels on the sphere', '球面两层的母模型与激发'),
    ('III', '02-charged', 9, 10, 'Quasihole spaces', '准空穴空间'),
    ('VI', '04-torus', 11, 11, 'Torus kernels', '环面最密核'),
    ('XII', 'jk-higher', 12, 18, 'Three or more filled levels', '三层及更高层')
]
for paper, slug, lo, hi, en, zh in sections:
    entry = loc[f'JK{lo:02d}']['body'].lower()
    guide.append(f'| {paper} | [{en}](papers/{slug}.en.md#{entry}) · [PDF](pdf/{slug}.en.pdf) '
                 f'| [{zh}](papers/{slug}.md#{entry}) · [PDF](pdf/{slug}.pdf) | '
                 + ' · '.join(f'[JK{i:02d}](#jk{i:02d})' for i in range(lo,hi+1))+' |')
out = guide[:4] + ['\n'.join(guide[4:])]
if formal:
    out.append('**Lean 4 · 完整形式化证明** · ' +
               ' · '.join(f'[{k}](lean/COVERAGE.md#{k.lower()})' for k in formal))
out += [
    'The Jastrow exponent p is positive and even. JK denotes the Jain–Kamilla prescription '
    'on the sphere. The torus requires the Pu–Wu–Jain correction. HC retains one '
    'Vandermonde factor inside the full projection and the other p−1 outside it. '
    'Overlaps refer to absolute amplitudes between normalized states.',
    'p 表示实际 Jastrow 指数，取正偶数。球面 JK 指 Jain–Kamilla 逐列投影，'
    '环面另用 Pu–Wu–Jain 修正。单幂 HC 把一份范德蒙德因子放入整体投影，另 p−1 份留在投影外。'
    '重叠均指归一化态内积的绝对值。'
]
for paper, slug, lo, hi, en, zh in sections:
    out.append(f'## {paper} · {en} · {zh}')
    for i in range(lo,hi+1):
        k = f'JK{i:02d}'
        spec = loc[k]
        assert spec['paper'] == slug
        title, statements = items[k]
        out += [f'### {k}']
        for lng, suffix, proof in [(1,'.en','Proof'),(0,'','证明')]:
            entry = f'papers/{slug}{suffix}.md'
            further = ''.join(f' · [{label[lng]}]({entry}#{section.lower()})'
                              for section, label in spec.get('also', {}).items())
            out += [f"**[{title[lng]}]({entry}#{spec['body'].lower()})** · "
                    f"[{proof}]({entry}#{spec['proof'].lower()}){further}", statements[lng]]
        if k in formal:
            out.append(f'[Lean 4 · {k}](lean/COVERAGE.md#{k.lower()})')
assert len(loc) == len(items) == 18
(repo/'JK.md').write_text('\n\n'.join(out)+'\n',encoding='utf-8',newline='\n')
