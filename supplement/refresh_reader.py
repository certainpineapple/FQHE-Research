"""Refresh the offline reader's data after rebuilding the papers. Python stdlib."""
from pathlib import Path
import json
import html
import re

base = Path(__file__).resolve().parent
repo = base.parent
start = '<script id="content" type="application/json">'
end = '</script>'

def read(path):
    return path.read_text(encoding="utf-8-sig")

def page(article, anchor):
    content = read(repo / "papers" / (article + ".md"))
    header = re.search(r"^## " + re.escape(anchor) + r"\s*$", content, re.I | re.M)
    if not header:
        raise ValueError((article,anchor))
    hit = re.search(r"/([0-9]+)\.png\)", content[header.end():])
    return int(hit[1])

def data():
    paths = [base / x for x in ("README.md", "CHECKS.md", "REVIEW.md")]
    paths += sorted((base / "proofs").rglob("*.md"))
    docs = {path.relative_to(base).as_posix(): read(path) for path in paths}
    titles = {}
    for file, text in docs.items():
        heading = re.search(r"^#\s+(.+)$", text, re.M)
        titles[file] = heading[1].strip() if heading else Path(file).stem
    catalog = json.loads(read(repo / "checks/papers.json"))
    results = read(repo / "checks/results.txt").splitlines()
    slots = {line.split("|")[0]: i for i,line in enumerate(results)
             if re.match(r"^[A-Z]+\d\d\|",line)}
    proof = json.loads(read(repo / 'checks/proof_sections.json'))
    projections = json.loads(read(repo / 'checks/jk/locations.json'))
    groups, rows = {}, {}
    sections = re.split(r"(?m)^### ([A-Z]+\d\d)\s*$", docs["README.md"])
    for key, body in zip(sections[1::2],sections[2::2]):
        pos = slots[key]
        _,anchor,zh,en = results[pos].split("|")
        slug,part,_,title,_ = next(r for r in catalog if key in r[2].split())
        groups[part] = title[0]
        sources = re.findall(r"\]\((proofs/[^)\n]+?\.md)\)",body)
        if (not sources and key not in projections) or not all(p in docs for p in sources):
            raise ValueError((key,sources))
        summary = results[pos+1]
        proof_anchor = proof.get(key,anchor)
        supplementary = projections.get(key, {}).get('also', {})
        additional = [dict(zh=names[0], en=names[1], zhPage=page(slug, ref), enPage=page(slug+'.en', ref))
                      for ref, names in supplementary.items()]
        rows[key] = dict(name=zh, en=en, related=additional, summary=html.unescape(summary),
                         text_en=html.unescape(results[pos+2]),
                         proof=page(slug,proof_anchor), proofEn=page(slug+".en",proof_anchor),
                         part=part, slug=slug, intro=body.strip().split("\n\n")[1],
                         sources=sources, page=page(slug,anchor), pageEn=page(slug+".en",anchor))
    if not projections.keys() <= rows.keys():
        raise ValueError("Projection statements missing from the reader")
    return dict(docs=docs, rows=rows, titles=titles, groups=groups)

if __name__ == "__main__":
    target = base / "reader.html"
    left, tail = read(target).split(start, 1)
    _, right = tail.split(end, 1)
    info = data()
    packed = json.dumps(info, ensure_ascii=False, separators=(",", ":")).replace("<",r"\u003c")
    target.write_text(left + start + packed + end + right, encoding="utf-8", newline="\n")
    print(len(info["rows"]), "result pages,", len(info["docs"]), "embedded documents")
