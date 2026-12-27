"""Refresh the offline reader's data after rebuilding the papers. Python stdlib."""
from pathlib import Path
import json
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
             if re.match(r"^[A-Z]\d\d\|",line)}
    groups, rows = {}, {}
    sections = re.split(r"(?m)^### ([A-Z]\d\d)\s*$", docs["README.md"])
    for key, body in zip(sections[1::2],sections[2::2]):
        pos = slots[key]
        _,anchor,zh,en = results[pos].split("|")
        slug,part,_,title,_ = next(r for r in catalog if key in r[2].split())
        groups[part] = title[0]
        sources = re.findall(r"\]\((proofs/[^)\n]+?\.md)\)",body)
        if not sources or not all(p in docs for p in sources):
            raise ValueError((key,sources))
        summary = results[pos+1].replace("<sub>φ</sub>", "φ").replace("<sup>∗</sup>", "∗")
        rows[key] = dict(name=zh, en=en, summary=re.sub("<[^>]+>","",summary),
                         part=part, slug=slug, intro=body.strip().split("\n\n")[1],
                         sources=sources, page=page(slug,anchor), pageEn=page(slug+".en",anchor))
    return dict(docs=docs, rows=rows, titles=titles, groups=groups)

if __name__ == "__main__":
    target = base / "reader.html"
    left, tail = read(target).split(start, 1)
    _, right = tail.split(end, 1)
    info = data()
    packed = json.dumps(info, ensure_ascii=False, separators=(",", ":")).replace("<",r"\u003c")
    target.write_text(left + start + packed + end + right, encoding="utf-8", newline="\n")
    print(len(info["rows"]), "result pages,", len(info["docs"]), "embedded documents")
