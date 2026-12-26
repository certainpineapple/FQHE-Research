# 核验与复算 · Verification

[Overview](README.md) · [贡献说明](AI_CONTRIBUTIONS.md)

## Lean 4 · A01–A03

[逐项命题与源码 · Statements and sources](lean/COVERAGE.md) · [编译和公理检查 · Build and audit](lean/README.md)

A01、A02 和 A03 覆盖各自所列的全部闭壳层及正整数 p。默认构建导入三项证明。单独运行 [Audit.lean](lean/Audit.lean) 可检查公开声明及所有导入的工程定理依赖的公理。

A01, A02 and A03 cover every closed shell in their respective ranges and every positive integer p. The default build imports all three proofs. Run the separate audit to check the axioms used by the public entries and all imported project theorems.

## 核验与复算脚本 · Reproducible checks

正文是解析研究稿。以下 14 个复算脚本使用 Python 3.12，符号计算使用 SymPy 1.14.0。有限算例用于复核推导中的具体步骤。

| 文件 | 核对内容 |
|---|---|
| [six_symbolic.py](checks/six_symbolic.py) | I 的六体测量列向量叉积与式 (22) 的法向量 |
| [verify_jain_cusp.py](checks/verify_jain_cusp.py) | I 的几何恒等式与小尺寸算术交叉检验 |
| [minimality.py](checks/minimality.py) | I 的 A05，显式生成元的 36 项有理数检验及 p = 2 的两套有限域秩计算 |
| [four_channels.py](checks/four_channels.py) | I A06，三至五体最低次数与四项下界所用的六体见证 |
| [jain_contact.py](checks/jain_contact.py) | I A07，球面 Riesz 对偶、最高权投影、归一化、后裔及[六份有理数表](checks/contact_tables/) |
| [contact_tables.py](checks/contact_tables.py) | I A07，逐个 Slater 基矢独立读取接触导数，另核对一般 p 的六体见证 |
| [contact.py](checks/contact.py) | II 单空穴证明中六元次数 18 的平移核及三个系数 |
| [poles.py](checks/poles.py) | III 两极极限中的平面矩阵 |
| [contact_check.py](checks/contact_check.py) | III 以接触积分独立求得同一有理数，检验线性方程 |
| [tail.py](checks/tail.py) | III 的五体尾部界，输出 checks/tail.csv |
| [orbital_check.py](checks/oes/orbital_check.py) | IV，直接从 Vandermonde 幂计算轨道纠缠矩阵的有理秩 |
| [cauchy.py](checks/oes/cauchy.py) | IV 式 (26)，有限 Cauchy 行列式的有理数特化 |
| [identity.py](checks/oes/identity.py) | IV 式 (31)，逐系数检查商环中的算符恒等式 |
| [quotient.py](checks/oes/quotient.py) | IV，过滤空间维数、递推和初值 |

从仓库根目录依次运行，保留 Python 断言。Run from the repository root with assertions enabled.

```sh
python -m pip install sympy==1.14.0
python -B checks/six_symbolic.py
python -B checks/verify_jain_cusp.py
python -B checks/minimality.py
python -B checks/four_channels.py
python -B checks/jain_contact.py
python -B checks/contact_tables.py
python -B checks/contact.py
python -B checks/poles.py
python -B checks/contact_check.py
python -B checks/tail.py
python -B checks/oes/orbital_check.py
python -B checks/oes/cauchy.py
python -B checks/oes/identity.py
python -B checks/oes/quotient.py
```

III 中两种方法都得到 54130344250743 / 935358180945625。大角动量结论使用正文的单调包络估计，CSV 中逐行列出的值仅供复算。

## A05

[固定截断下的六体最小性](papers/01-jain.md#minimality) · [Minimum body order at fixed cutoff](papers/01-jain.en.md#minimality) · [Python](checks/minimality.py)

第一篇式 (41)、(46) 分别给出两对和一对粒子合并后的商多项式。脚本先在五个坐标互异时直接计算行列式，再用有理数插值取重合值。p = 1、2、3、4、5、8 各核对六个值。p = 2 时，一对限制的系数为 455。

Equations (41) and (46) give the quotient polynomials after merging two pairs and one pair, respectively. The script evaluates the determinant at distinct coordinates and uses rational interpolation to reach coincidence. It checks six values at each of p = 1, 2, 3, 4, 5, 8. The one-pair coefficient at p = 2 is 455.

| 五粒子总次数 · Total degree | 21 | 22 | 23 | 24 | 25 | 26 |
|---|---:|---:|---:|---:|---:|---:|
| 两对层上界 · Two-pair bound | 1 | 3 | 5 | 8 | 11 | 15 |
| 一对层上界 · One-pair bound | 0 | 1 | 2 | 4 | 7 | 11 |
| 取值秩 · Evaluation rank mod 65521 | 1 | 4 | 7 | 12 | 18 | 26 |
| 系数秩 · Coefficient rank mod 1000003 | 1 | 4 | 7 | 12 | 18 | 26 |

表中只取 p = 2。两套计算分别使用互异点上的混合偏导和 Vandermonde 平方的单项式展开。两种秩都达到上界之和。一般 p、所有次数的局部空间等式由第 10 节的显式生成元给出。第 11 至 12 节另证明大闭壳的切片张成和有限测量的完备性。

The table concerns p = 2 only. Point evaluation uses mixed derivatives at distinct coordinates. The coefficient calculation expands the squared Vandermonde in monomials. Both ranks attain the sum of the bounds. Section 10 proves the local space equality for every degree and every positive integer p by explicit generators. Sections 11 and 12 give separate arguments for spanning by large closed shells and completeness of the finite measurements.

## Contact checks

[四项精简](papers/01-jain.md#reduction) · [Four multiplets](papers/01-jain.en.md#reduction) · [局域接触积分](papers/01-jain.md#contact) · [Contact operators](papers/01-jain.en.md#contact)

在仓库根目录运行以下命令，可将六张表另外生成到本地目录。每行的权重已经含有球面内积，乘的是式 (83) 的除阶乘偏导。Z 是整组的范数平方，只使用一次。表中零系数也保留。同一 (F,k) 分组的各行合起来表示同一个方向。p = 2 的三至六体算符与精简模型逐项相等，与式 (24) 的完整模型在正耦合下等核。

Regenerate all six tables in a separate directory with the command below. Entries multiply the divided derivatives in Eq. (83) and already include the spherical metric. Apply Z once per multiplet. Each (F,k) group gives one direction. The contact integrals reproduce the reduced interaction. For positive couplings its kernel equals that of the full model in Eq. (24).

~~~sh
python -B checks/jain_contact.py --out logs/tables 6 11 12 16 21 26
~~~

| F | [表 · Table](checks/contact_tables/) | 六体非零有序系数 / 总数 · Nonzero six-body entries / total |
|---|---|---|
| 6 | [TSV](checks/contact_tables/derivatives_F6.tsv) | 无六体项 · absent |
| 11 | [TSV](checks/contact_tables/derivatives_F11.tsv) | 58 / 58 |
| 12 | [TSV](checks/contact_tables/derivatives_F12.tsv) | 87 / 88 |
| 16 | [TSV](checks/contact_tables/derivatives_F16.tsv) | 170 / 170 |
| 21 | [TSV](checks/contact_tables/derivatives_F21.tsv) | 197 / 197 |
| 26 | [TSV](checks/contact_tables/derivatives_F26.tsv) | 199 / 199 |

独立读表程序覆盖 F = 6、11、12 的 6505 个 Slater 基矢，其中 1155 个总次数不足，其余 5350 个直接计算二项式行列式。配对见证的核对范围为 1 ≤ p ≤ 50。四项最小性要求固定正投影清单及从 N = 4 开始的所有闭壳，和 A05 的充分大闭壳体数下界有不同的假设。

The independent table check covers 6505 Slater inputs at F = 6, 11, 12. Of these, 1155 have insufficient degree and 5350 are tested by direct binomial determinants. Pairing witnesses are checked for 1 ≤ p ≤ 50. The four-term lower bound concerns a fixed list of positive projectors working from N = 4 onward. A05 instead bounds body order on sufficiently large shells, allowing signed terms.

## Orbital checks

[有限轨道切割](papers/04-laughlin-oes.md#bound) · [Orbital entanglement counting](papers/04-laughlin-oes.en.md#bound)

| 检验 · Check | 覆盖 · Coverage |
|---|---|
| Orbital ranks · 分块秩 | m = 2, N = 2…9 and m = 3, N = 2…8, all cuts with nonempty groups. Largest sizes give 492 and 399 nonzero bounds, respectively, all saturated. 另查 m = 4 至 N = 5，m = 5 至 N = 4，只检验上界。 |
| Eq. (26) · 行列式 | 28 rational specializations with 2 ≤ n ≤ 8. 核对式 (26) 左侧以 Vandermonde 行列式归一化后的值。 |
| Eq. (31) · 商环 | 18 matching cuts. All 2 ≤ n ≤ 6 and n = 7 with a ≤ 3. 超出 ab 的项也检查。 |
| Eqs. (43), (51)–(55) · 递推 | Matching cuts for 2 ≤ n ≤ 9 through h = min(a(n−1), ab+2). 27776 recurrence and boundary checks. |

这些测试不对所有 m 断言等号。解析证明覆盖的切割以轨道 0 开始，单次分成两侧。The equality proof covers m = 2 and 3 for every finite size, with a single cut in the ordered orbitals. It gives no entanglement energies.

## Reading and building · 阅读与编译

[English guide](pdf/overview-en.pdf) · [中文导读](pdf/overview-zh.pdf) · [Collected papers](pdf/FQHE-en.pdf) · [中文合订本](pdf/FQHE-zh.pdf)

Both editions include all proofs. In a collected PDF, click a result on the opening four pages to reach its proof. The left running header returns to that paper’s index. The printed page numbers follow each individual paper. The guide contains only the four result pages.

两种语言均含完整证明。合订本前四页列出结论，点击编号或同一行的标题跳到相应证明，点击正文页左上角返回该篇索引。页脚沿用单篇页码。独立导读只收四页结果。

| Paper | English LaTeX | 中文 LaTeX |
|---|---|---|
| I | [Jain](papers/01-jain/en.tex) | [两层序列](papers/01-jain/zh.tex) |
| II | [Charged sectors](papers/02-charged/en.tex) | [带电扇区](papers/02-charged/zh.tex) |
| III | [Schur complement](papers/03-schur/en.tex) | [静态消元](papers/03-schur/zh.tex) |
| IV | [Laughlin OES](papers/04-laughlin-oes/en.tex) | [轨道纠缠谱](papers/04-laughlin-oes/zh.tex) |

Each file contains a complete paper, including the preamble and the opening result page. With XeLaTeX, ctex, amsmath, amsthm, mathrsfs and Chinese fonts installed, run `xelatex en.tex` or `xelatex zh.tex` twice in the paper directory to build one edition with bookmarks. The [initial Markdown drafts](source/) of I–III are historical snapshots. Edit the TeX sources above.

每个文件都含完整的导言区、首页结论和正文。安装 XeLaTeX、ctex、amsmath、amsthm、mathrsfs 和中文字体后，在单篇目录中连续运行两次 `xelatex zh.tex` 或 `xelatex en.tex`，即可得到带书签的对应版本。前三篇的[原 Markdown 稿](source/)仅作存档，当前版本以 TeX 为准。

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

Run the 14 Python checks above with assertions enabled. For I the scripts check the symbolic six-body normal, selected identities of the parameter curve and the local generators in A05, the reduced directions and the contact operators. For II they check the six-variable translation kernel at degree 18 and three coefficient coordinates. For III they reconstruct the planar matrices, independently recover the exact contact value 54130344250743 / 935358180945625, and bound the tail. For IV the checks compare orbital ranks, determinants and quotient-ring relations. The CSV for III samples the envelope. Its extension to all larger angular momenta uses the monotonicity argument in D04.

The scripts check selected algebraic identities and exact arithmetic. The general dimension bound, cross-flux argument, injectivity and asymptotic estimates require review of the proofs. The collection has no whole-paper formal verification.
