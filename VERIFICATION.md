# 核验与复算 · Verification

[Overview](README.md) · [贡献说明](AI_CONTRIBUTIONS.md)

## 首版核验

正文是解析研究稿。以下六个脚本已经运行通过，使用 Python 3.12 和 SymPy 1.14.0。有限算例只用来检查推导。任何一个脚本的成功退出都不能代替一般性证明。

| 文件 | 核对内容 |
|---|---|
| [six_symbolic.py](checks/six_symbolic.py) | I 的六体测量列向量叉积与式 (22) 的法向量 |
| [verify_jain_cusp.py](checks/verify_jain_cusp.py) | I 的几何恒等式与小尺寸算术交叉检验 |
| [contact.py](checks/contact.py) | II 单空穴证明中六元次数 18 的平移核及三个系数 |
| [poles.py](checks/poles.py) | III 两极极限中的平面矩阵 |
| [contact_check.py](checks/contact_check.py) | III 以接触积分独立求得同一有理数，检验线性方程 |
| [tail.py](checks/tail.py) | III 的五体尾部界，输出 checks/tail.csv |

从仓库根目录依次运行，保留 Python 断言。

```sh
python -m pip install sympy==1.14.0
python -B checks/six_symbolic.py
python -B checks/verify_jain_cusp.py
python -B checks/contact.py
python -B checks/poles.py
python -B checks/contact_check.py
python -B checks/tail.py
```

III 中两种方法都得到 54130344250743 / 935358180945625。大角动量结论使用正文的单调包络估计，CSV 中逐行列出的值仅供复算。

## Reading and building · 阅读与编译

[English guide](pdf/overview-en.pdf) · [中文导读](pdf/overview-zh.pdf) · [Collected papers](pdf/FQHE-en.pdf) · [中文合订本](pdf/FQHE-zh.pdf)

Both editions include all proofs. In a collected PDF, click a result on the opening three pages to reach its proof. The left running header returns to that paper’s index. The printed page numbers follow each individual paper. The guide contains only the three result pages.

两种语言均含完整证明。合订本前三页列出结论，点击编号或同一行的标题跳到相应证明，点击正文页左上角返回该篇索引。页脚沿用单篇页码。独立导读只收三页结果。

| Paper | English LaTeX | 中文 LaTeX |
|---|---|---|
| I | [Jain](papers/01-jain/en.tex) | [两层序列](papers/01-jain/zh.tex) |
| II | [Charged sectors](papers/02-charged/en.tex) | [带电扇区](papers/02-charged/zh.tex) |
| III | [Schur complement](papers/03-schur/en.tex) | [静态消元](papers/03-schur/zh.tex) |

Each file contains a complete paper, including the preamble and the opening result page. With XeLaTeX, ctex, amsmath, mathrsfs and Chinese fonts installed, run `xelatex en.tex` or `xelatex zh.tex` twice in the paper directory to build one edition with bookmarks. The [original Markdown files](source/) are archived snapshots.

每个文件都含完整的导言区、首页结论和正文。安装 XeLaTeX、ctex、amsmath、mathrsfs 和中文字体后，在单篇目录中连续运行两次 `xelatex zh.tex` 或 `xelatex en.tex`，即可得到带书签的对应版本。[原 Markdown 稿](source/) 留作存档。

The [build script](checks/build.py) adds clickable result links, renders the online pages and records build details in `logs/`. Run it at the repository root. A full build also regenerates both guides, both collected volumes and the README.

[编译脚本](checks/build.py) 给单篇 PDF 添加从结论到证明的跳转，生成在线正文和逐页预览，并将编译记录写入 `logs/`。在仓库根目录执行以下命令可全量重建，包括双语导读、合订本和仓库首页。

```sh
python -m pip install pymupdf pillow
python -B checks/build.py
```

To rebuild both editions of Paper I or just the Chinese edition of Paper II, use the corresponding command below. A partial build updates only the selected papers. Run a full build before publishing.

下面两条命令分别编译第一篇的中英两版和第二篇的中文版。单篇编译只更新选中的稿件与预览，发布前请全量编译。

```sh
python -B checks/build.py 01-jain
python -B checks/build.py 02-charged --lang zh
```

When revising a result, update both TeX files and the [online result index](checks/results.txt). Its section keys match the first argument of `\papersection` in each edition.

修改结论时，请同步更新两份 TeX 稿和[在线结论表](checks/results.txt)。表中的章节标识对应两版 `\papersection` 的第一个参数。

## Scope of checks

Run the six Python commands above with assertions enabled. For I the scripts check the symbolic six-body normal and selected identities of the parameter curve. For II they check the six-variable translation kernel at degree 18 and three coefficient coordinates. For III they reconstruct the planar matrices, independently recover the exact contact value 54130344250743 / 935358180945625, and bound the tail. The CSV samples the envelope. Its extension to all larger angular momenta uses the monotonicity argument in D04.

The scripts check selected algebraic identities and exact arithmetic. The general dimension bound, cross-flux argument, injectivity and asymptotic estimates require review of the proofs. The collection has no whole-paper formal verification.
