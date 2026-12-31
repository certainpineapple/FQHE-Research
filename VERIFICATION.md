# 核验与复算 · Verification

[Overview](README.md) · [贡献说明](AI_CONTRIBUTIONS.md)

## 双语稿与证明 · Manuscripts and proofs

[分篇审查记录 · Review](supplement/REVIEW.md) · [命题与证明 · All results](RESULTS.md) · [JK 与 HC · Projection guide](JK.md)

十二篇中英文论文各自从独立的 TeX 文件编译。投影专题的 18 项结果分布在第 XI、III、VI 和 XII 篇。第 XI、XII 篇为独立稿，第 III、VI 篇分别增补准空穴和环面结论。第 VI 篇沿用 I05 编号，补足物理内积下正交归一标架的推导。各项的物理陈述与证明分别链接。

Each language edition of the twelve papers builds from a standalone TeX source. The 18 projection results appear in two new articles, XI and XII, and in the revised quasihole and torus articles, III and VI. The proof of I05 in VI makes the orthonormal frame in the physical inner product explicit. Each result links separately to the statement and proof.

[局部计算及运行条件 · Local calculations](checks/jk/README.md) · [两种语言的章节及公式标签 · Section and label map](checks/jk/locations.json)

构建会核对 JK01–JK18 对 57 个原始论证位置的覆盖，并在两版 LaTeX 辅助文件中解析相应页码。页码保存在各篇的 <code>logs/*-build.json</code> 中。局域矩阵与多项式计算只复核所列等式。电子空间上的完备性、对任意闭壳的推广和热力学估计依靠相应证明。

The build checks the 57 source references assigned to JK01–JK18 and resolves their pages in each edition from the LaTeX auxiliary files. Per-paper records are written to <code>logs/*-build.json</code>. The executable checks verify the indicated polynomial and matrix calculations. Completeness in the electronic space, extension to all stated shells and thermodynamic estimates depend on the proofs.

## 上一轮新增 22 项的重建 · Earlier rebuild for the 22 additions

[22 项新增命题的技术推导、输入与证书](supplement/README.md) · [重算范围与待查项](supplement/REVIEW.md)

新增项按结论编号挂接。两层新增 B10，三层新增 21 项。当时保留了原 54 项的编号和已有的五项 Lean 证明。下列早期复算表只说明所列项目。该轮从源码重建了当时列为待核的有限矩阵。共用输入、独立重算与旧版日志分别列在审查表。

The technical index links 22 additions, including the two-level B10. That revision retained the 54 existing IDs and the five Lean proofs then available. The review records the source rebuild of the previously outstanding matrices, the shared calculations and the superseded historical test. The original working derivations are archived in Chinese. The revised manuscripts contain both English and Chinese accounts of the arguments and the scope of the computations.

## Lean 4 · 37/94

[逐项命题与源码 · Statements and sources](lean/COVERAGE.md) · [编译和公理检查 · Build and audit](lean/README.md)

[A01](lean/COVERAGE.md#a01) · [A02](lean/COVERAGE.md#a02) · [A03](lean/COVERAGE.md#a03) · [A04](lean/COVERAGE.md#a04) · [A05](lean/COVERAGE.md#a05) · [A06](lean/COVERAGE.md#a06) · [A07](lean/COVERAGE.md#a07) · [A08](lean/COVERAGE.md#a08) · [A09](lean/COVERAGE.md#a09) · [A10](lean/COVERAGE.md#a10) · [B01](lean/COVERAGE.md#b01) · [B02](lean/COVERAGE.md#b02) · [B03](lean/COVERAGE.md#b03) · [B04](lean/COVERAGE.md#b04) · [B05](lean/COVERAGE.md#b05) · [B06](lean/COVERAGE.md#b06) · [B09](lean/COVERAGE.md#b09) · [C01](lean/COVERAGE.md#c01) · [C02](lean/COVERAGE.md#c02) · [D01](lean/COVERAGE.md#d01) · [D02](lean/COVERAGE.md#d02) · [D03](lean/COVERAGE.md#d03) · [D04](lean/COVERAGE.md#d04) · [D05](lean/COVERAGE.md#d05) · [D06](lean/COVERAGE.md#d06) · [E01](lean/COVERAGE.md#e01) · [E02](lean/COVERAGE.md#e02) · [E03](lean/COVERAGE.md#e03) · [E04](lean/COVERAGE.md#e04) · [E05](lean/COVERAGE.md#e05) · [F05](lean/COVERAGE.md#f05) · [H01](lean/COVERAGE.md#h01) · [H03](lean/COVERAGE.md#h03) · [H04](lean/COVERAGE.md#h04) · [JK01](lean/COVERAGE.md#jk01) · [JK02](lean/COVERAGE.md#jk02) · [JK04](lean/COVERAGE.md#jk04)

本次新增 [B09](lean/COVERAGE.md#b09) · [D04](lean/COVERAGE.md#d04) · [D05](lean/COVERAGE.md#d05) · [D06](lean/COVERAGE.md#d06) · [F05](lean/COVERAGE.md#f05) · [H03](lean/COVERAGE.md#h03) · [JK01](lean/COVERAGE.md#jk01) · [JK02](lean/COVERAGE.md#jk02) · [JK04](lean/COVERAGE.md#jk04)。其中 B09 限于 N = 8、p = 2、电子磁通 17。F05 先固定轨道窗，再取满足阈值的大球面。JK04 对每个磁通要求各粒子数共用同一清单。使用某个编号下的引理不代表已覆盖该编号的全部结论。

The nine additions are B09, D04–D06, F05, H03, JK01, JK02 and JK04. B09 concerns N = 8, p = 2 and electron flux 17. F05 fixes the orbital window before taking a sufficiently large sphere. At each flux JK04 requires a common list across particle numbers. A supporting lemma counts toward its own result ID only once the full statement is covered.

使用锁定的依赖从源码重建，以 Lean 4.19.0 分别导入 37 个入口并检查其声明。[联合审计](lean/Audit.lean)遍历 850 个不同的公开声明和 30,155 条工程定理，两组有重叠。公理依赖限于 `propext`、`Classical.choice` 和 `Quot.sound`。形式化假设与论文物理定义的对应见[逐项说明](lean/COVERAGE.md)。

After a source rebuild against pinned dependencies, Lean 4.19.0 checked the 37 result modules separately. The [joint audit](lean/Audit.lean) covered 850 distinct public declarations and 30,155 project theorems. The two sets overlap. Their axiom dependencies were limited to `propext`, `Classical.choice` and `Quot.sound`. The [tables](lean/COVERAGE.md) relate the formal assumptions to the physical statements.

JK01–JK18 的[稿件复核](supplement/REVIEW.md)与 Lean 分开记录。现有 Lean 覆盖其中三项，即 JK01、JK02、JK04。

The [manuscript review](supplement/REVIEW.md) of JK01–JK18 is recorded separately. The Lean audit covers three of those results, JK01, JK02 and JK04.

### I05 and N01 · 扭转陈数与零扭转秩

[I05](RESULTS.md#i05) uses the zero-twist ranks from [N01](RESULTS.md#n01). The current Lean set excludes I05 until this input is also available. In Appendix H of Paper VI, (I05.2) is an unnormalized frame. The following normalization gives the physical Berry connection without changing the determinant winding. The values 3 and 33 are unchanged.

第六篇附录 H 先用 [N01](RESULTS.md#n01) 给出的秩 7、77，再推得 [I05](RESULTS.md#i05) 的扭转陈数。当前 Lean 未覆盖秩的推导，故不计 I05。式 (I05.2) 是未归一化标架。附录补出物理 Berry 联络所用的归一化，行列式绕数和陈数 3、33 均不变。

## 核验与复算脚本 · Reproducible checks

以下 43 个复算脚本使用 Python 3.12，符号计算使用 SymPy 1.14.0，粒子支撑的整数矩阵核对还用 NumPy 1.26.4。B06、B07 的部分有限维秩论证使用下列精确证书。其余有限算例用于核对推导中的具体步骤。

| 文件 | 核对内容 |
|---|---|
| [six_symbolic.py](checks/six_symbolic.py) | I 的六体测量列向量叉积与式 (22) 的法向量 |
| [verify_jain_cusp.py](checks/verify_jain_cusp.py) | I 的几何恒等式与小尺寸算术交叉检验 |
| [minimality.py](checks/minimality.py) | I 的 A05，显式生成元的 36 项有理数检验及 p = 2 的两套有限域秩计算 |
| [four_channels.py](checks/four_channels.py) | I A06，三至五体最低次数与四项下界所用的六体见证 |
| [jain_contact.py](checks/jain_contact.py) | I A07，球面 Riesz 对偶、最高权投影、归一化、后裔及[六份有理数表](checks/contact_tables/) |
| [contact_tables.py](checks/contact_tables.py) | I A07，在 p = 2 时逐个 Slater 基矢独立读取接触导数，另核对一般 p 的六体见证 |
| [squeezing.py](checks/squeezing.py) | I A08，合法挤压、支配序、最高权核与完整聚类核比较 |
| [squeezing_spin.py](checks/squeezing_spin.py) | I A08，费米十粒子完整单态空间上的精确限制秩 |
| [squeezing_graph.py](checks/squeezing_graph.py) | I A08，图的组内边权、最大配对限制和根系数符号 |
| [rotation.py](checks/rotation.py) | I A09，直接计算六体允许空间、单变量截断、局域多重态数及增加磁通后的反例 |
| [contact.py](checks/contact.py) | III 单空穴证明中六元次数 18 的平移核及三个系数 |
| [poles.py](checks/poles.py) | IV 两极极限中的平面矩阵 |
| [contact_check.py](checks/contact_check.py) | IV 以接触积分独立求得同一有理数，检验线性方程 |
| [tail.py](checks/tail.py) | IV 的五体尾部界，输出 checks/tail.csv |
| [series_charge.py](checks/series_charge.py) | I A04 与 III B02–B07，传递矩阵、三人合并、六体列、四粒子投影及自旋重数 |
| [series_contact.py](checks/series_contact.py) | I A06–A07，任意正整数 p 的局域接触项和归一化 |
| [series_kernel.py](checks/series_kernel.py) | III B06，直接在对称单项式上计算小尺寸的全序列最高权重数 |
| [series_holes.py](checks/series_holes.py) | III B07，四名未配对粒子的符号秩上界 |
| [series_poles.py](checks/series_poles.py) | III B07，极点相消与双点构造的独立性检验 |
| [series_jack.py](checks/series_jack.py) | III B07，六组 Jack 整数证书和六体测量的有理函数秩 |
| [series_clusters.py](checks/series_clusters.py) | IV D03、D04、D07，两簇接触能、正差及充分阈值 |
| [series_support.py](checks/series_support.py) | IV D04–D06，三体截断、四体相容性与奇偶极限 |
| [orbital_check.py](checks/oes/orbital_check.py) | X，直接从 Vandermonde 幂计算轨道纠缠矩阵的有理秩 |
| [cauchy.py](checks/oes/cauchy.py) | X 式 (26)，有限 Cauchy 行列式的有理数特化 |
| [identity.py](checks/oes/identity.py) | X 式 (31)，逐系数检查商环中的算符恒等式 |
| [quotient.py](checks/oes/quotient.py) | X，过滤空间维数、递推和初值 |
| [count.py](checks/holes/count.py) | III，旋转表示、两个中心上的插值与积分、充分尺寸 |
| [particle.py](checks/support/particle.py) | IV，两色行列式、切片张成的有限矩阵秩及保留侧的二、三粒子投影 |
| [regularize.py](checks/support/regularize.py) | III，独立核对可去极点构造中的抵消与系数 |
| [verify.py](checks/torus/verify.py) | VI，环面次数型与局域系数核对 |
| [eight_cf.py](checks/eight_cf.py) | III B09，八电子精确投影及各自旋的有理秩 |
| [torus/response.py](checks/torus/response.py) | VI，中心周期、扭转响应中的有限变换、局部钉扎的多项式代入 |
| [readout.py](checks/readout.py) | V，球面切割的读出矩阵及有限域秩 |
| [edge/disk_check.py](checks/edge/disk_check.py) | V，整数分拆计算圆盘边缘级数 |
| [edge/finite.py](checks/edge/finite.py) | 小尺寸对照，七人和九人的最高权方程，独立于大体系边缘证明 |
| [edge/local.py](checks/edge/local.py) | V、VIII，六人最低次项和接触方向 |
| [edge/pencil.py](checks/edge/pencil.py) | VIII，十二人的六列及有限接触矩阵 |
| [edge/independent.py](checks/edge/independent.py) | VIII，十二电子行列式的独立有理数检查 |
| [gap/endpoint_check.py](checks/gap/endpoint_check.py) | IX，单缺陷系数和端点的有限恒等式 |
| [gap/two_check.py](checks/gap/two_check.py) | IX，双缺陷和六体接触的代入 |
| [gap/zero_check.py](checks/gap/zero_check.py) | IX，有限环面上的投影行列式及傅里叶和 |
| [oes/fermion_verify.py](checks/oes/fermion_verify.py) | X，奇数 Laughlin 指数的轨道窗支撑及分块秩 |
| [oes/edge_ideal.py](checks/oes/edge_ideal.py) | X，独立约束与所需体数的有限检验 |

从仓库根目录依次运行，保留 Python 断言。Run from the repository root with assertions enabled.

```sh
python -m pip install sympy==1.14.0 numpy==1.26.4
python -B checks/six_symbolic.py
python -B checks/verify_jain_cusp.py
python -B checks/minimality.py
python -B checks/four_channels.py
python -B checks/jain_contact.py
python -B checks/contact_tables.py
python -B checks/squeezing.py
python -B checks/squeezing_spin.py
python -B checks/squeezing_graph.py
python -B checks/rotation.py
python -B checks/contact.py
python -B checks/poles.py
python -B checks/contact_check.py
python -B checks/tail.py
python -B checks/series_charge.py
python -B checks/series_contact.py
python -B checks/series_kernel.py
python -B checks/series_holes.py
python -B checks/series_poles.py
python -B checks/series_jack.py
python -B checks/series_clusters.py 1 2 3 4 5 6 7 8
python -B checks/series_support.py
python -B checks/oes/orbital_check.py
python -B checks/oes/cauchy.py
python -B checks/oes/identity.py
python -B checks/oes/quotient.py
python -B checks/holes/count.py
python -B checks/support/particle.py
python -B checks/support/regularize.py
python -B checks/torus/verify.py
python -B checks/eight_cf.py
python -B checks/torus/response.py
python -B checks/readout.py
python -B checks/edge/disk_check.py
python -B checks/edge/finite.py
python -B checks/edge/local.py
python -B checks/edge/pencil.py
python -B checks/edge/independent.py
python -B checks/gap/endpoint_check.py
python -B checks/gap/two_check.py
python -B checks/gap/zero_check.py
python -B checks/oes/fermion_verify.py
python -B checks/oes/edge_ideal.py
```

IV 的 p = 2 两种方法都得到 54130344250743 / 935358180945625。大角动量结论使用正文的单调包络估计，CSV 中逐行列出的值仅供复算。

## Series

### 符号 · Notation

| 符号 · Symbol | 含义 | Meaning |
|---|---|---|
| N<sub>φ</sub> = 2Q | 球面磁通量子数。LLL 共有 2Q+1 个轨道 | Flux in flux quanta. The LLL has 2Q+1 orbitals. |
| N<sub>φ</sub><sup>∗</sup> = 2Q<sup>∗</sup> | 有效磁通，等于 N<sub>φ</sub>−p(N−1) | Effective flux after attaching p vortices |
| N<sub>φ,0</sub> = p(2n−1)+n−2 | 参考闭壳的磁通。n 是原来粒子数的一半 | Reference flux at closure with 2n particles |
| Λ₀, Λ₁, … | CF 能级从 0 起编号，占据数按此顺序排列 | CF levels, in the order used in occupation tuples |
| L, L<sub>z</sub> | 整个体系的总轨道角动量及其 z 分量 | Total orbital angular momentum of the system and its z component |
| J, M<sub>z</sub>, M | k 粒子组的总轨道角动量、磁量子数和相对角动量 M = kQ−J。磁量子数也记作 J<sub>z</sub> | Group angular momentum, magnetic component (also J<sub>z</sub>) and relative angular momentum M = kQ−J |
| a, m<sub>z</sub> | 轨道单项式 z<sup>a</sup> 的单粒子磁量子数为 Q−a | Orbital exponent and its magnetic quantum number Q−a |
| Δ, Δ<sub>N</sub> | Vandermonde 因子，p 是各篇 Jain 序列的 Jastrow 幂次 | Vandermonde factor. In the Jain papers p is the Jastrow exponent. |

第三篇 F03 以 μ 表示球面有效磁通，h 是空穴数。第一篇 A09 的 h 表示增加的磁通数，闭壳固定粒子数时每个新增磁通产生两个空穴。第六篇在环面上用 m = N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−pN 表示每层的轨道数，D = 2p+1。

F03 in Paper III uses μ for the effective flux on the sphere and h for the hole number. In A09, h counts added flux units. Each adds two holes at fixed closed-shell particle number. In VI, m = N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−pN is the degeneracy of each level on the torus and D = 2p+1.

第一、三篇用 d<sub>J</sub>(s) = p(s−1) 记 s 粒子的 Jastrow 因子对单个坐标贡献的次数，s = N 时简记 d<sub>J</sub>。第四篇在物理朗道能级之间分块，P 是全体粒子投到 LLL 的正交投影，P<sub>⊥</sub> = 1−P。第十篇独立使用 Laughlin 惯例，m 是填充 1/m 中的幂次。接触表以 N_phi 为磁通列名，沿用原文件名以保持已有链接有效。

In I and III, d<sub>J</sub>(s) = p(s−1) is the Jastrow degree per coordinate for s particles. We write d<sub>J</sub> when s = N. In IV, P projects every particle to the physical LLL and P<sub>⊥</sub> = 1−P. Paper X uses m for the Laughlin exponent at filling 1/m. The contact tables label the flux column N_phi and keep their filenames so existing links remain valid.

[投影与带电扇区](papers/02-charged.md#inversion) · [Charged sectors](papers/02-charged.en.md#inversion) · [静态消元](papers/03-schur.md#elimination) · [Static elimination](papers/03-schur.en.md#elimination)

两层部分使用非负有效磁通、两条填满的 CF Λ 能级以及正整数 p。填充为 ν = 2/(2p+1)。偶 p 给费米子，奇 p 给玻色子。电子最低层投影作用在整个乘积上。三层部分取 ν = 3/(3p+1)。本文不处理反向序列。文中的完整核、下界、有限尺寸秩分别陈述。带电态计数本身不能给出正能激发的排序。

For positive effective field, the two- and three-level closed shells use ν = 2/(2p+1) and 3/(3p+1). Here p is the actual Jastrow exponent. The projection acts on the entire product. Even p gives fermions and odd p gives bosons. Charged counts alone imply no ordering among positive levels.

### 接触项 · Contact terms

[A06](papers/01-jain.md#reduction) 证明两个不同的最小性结论。每项选一个正投影多重态。固定 N<sub>φ</sub> ≥ 5p+1，要求同一份清单同时还原 N = 2 至 6 的核，最少为 ⌊(p−1)/2⌋+4 项。若只要求所有闭壳唯一并保留原二体排斥，三至六体至少还需四项的证明在 p ≥ 3 时另要求二体允许空间上的三体零条件与磁通无关。p = 1、2 无该附加条件。体数下界 A05 有另一套假设。

At fixed N<sub>φ</sub> ≥ 5p+1, one positive multiplet per term, matching all kernels at N = 2 through 6 with the same local list takes exactly ⌊(p−1)/2⌋+4 terms. For the closure-only lower bound with the pair exclusions retained, the proof at p ≥ 3 fixes the triple conditions on the pair-allowed subspace across fluxes. No such additional restriction is needed at p = 1, 2. A05 addresses a different minimum, the body order at fixed cutoff.

[通用系数表生成器](checks/series_contact.py) 适用于任意 p 与非负磁通。默认重算六份已有的 2/5 表并逐行比对，另核对 p = 1、3、4 在 N<sub>φ</sub> = 5p+1、5p+2 处的表。每个 (N<sub>φ</sub>,k,m) 独立应用一次 Z，表中已包含球面内积和玻色子重复轨道的权重。生成指定的两组表可用以下命令。

The [table generator](checks/series_contact.py) accepts any p and nonnegative flux. Its default run matches all six published 2/5 tables row for row, then checks p = 1, 3, 4 at N<sub>φ</sub> = 5p+1 and 5p+2. The coefficients include the metric and the orbit multiplicities for bosons. Use Z once per (N<sub>φ</sub>,k,m). For example, run the following to export tables.

~~~sh
python -B checks/series_contact.py --p 3 --out logs/tables 16 17
python -B checks/series_contact.py --p 4 --out logs/tables 21 22
~~~

### 带电扇区 · Charged sectors

[series_charge.py](checks/series_charge.py) 对一般 p 符号核对三人组的两个导数系数。A04 的传递矩阵与直接求和比较取 p = 1…5、q = 1…4、n = 3…7。六体对称商有 74 列，平移核维数为 3。对 p = 1…9 独立乘回 Δ 的 p−1 次幂，逐列核对式 (B.20) 和 (B.21)。一般 p 的解析交换系数为 2(2p+1)/(3p+1)。

[series_kernel.py](checks/series_kernel.py) 直接解对称商的最高权方程 (B.29)，用逐元上限 f = N<sub>φ</sub>−(p−1)(N−1)。在有理数上求核后，将六体矩阵视为 p 的多项式矩阵。所用最高阶非零子式没有共同的正整数根。因此下表固定 N，但每一行都覆盖全部正整数 p。数字为最高权重数，末列含各自的 2L+1 简并度。

| N | f | 2L | 加六体前 · Before | 加六体后 · After | 总数 · States |
|---:|---:|---|---|---|---:|
| 5 | 5 | 3, 1 | 1, 1 | 1, 1 | 6 |
| 7 | 8 | 4, 2, 0 | 2, 1, 2 | 1, 1, 2 | 10 |
| 9 | 11 | 5, 3, 1 | 2, 3, 2 | 1, 1, 1 | 12 |
| 4 | 4 | 4, 2, 0 | 2, 0, 1 | 2, 0, 1 | 11 |
| 6 | 7 | 6, 4, 2, 0 | 3, 1, 3, 0 | 2, 1, 3, 0 | 28 |
| 8 | 10 | 8, 6, 4, 2, 0 | 4, 2, 6, 2, 4 | 2, 1, 5, 2, 4 | 60 |

奇数行为单空穴，偶数行为双空穴。N = 7 比 3n 多一个 L = 0 单态。N = 8 两层像占 45 态，额外 15 态为 2V₂ ⊕ V₁ ⊕ 2V₀。B05 的相干激子构造给出其中的 V₂ ⊕ V₁。仅凭总自旋无法确定剩下七个态的 CF 激子数。脚本还核对 N = 6、8 闭壳的两单态降为一单态。

The charge script tests the triple jets symbolically, transfer words at p = 1…5, q = 1…4, n = 3…7, and the degree-18 six-variable quotient at p = 1…9. The separate kernel script solves (B.29) over the rationals and checks that maximal minors have no common positive integer root in p. The table is uniform in p at the listed sizes. Odd N denotes one hole and even N two holes. Entries are spin multiplicities. The last column counts states. At seven particles an extra singlet precludes extending the 3n rule to n = 3. At eight particles the 60 states contain 45 two-level states and 2V₂ ⊕ V₁ ⊕ 2V₀ beyond them. The explicit coherent promotion in B05 gives V₂ ⊕ V₁. Spin counting alone leaves the CF exciton content of the other seven states undetermined.

### 双空穴和多空穴 · Two and more holes

[B07 中文](papers/02-charged.md#twoholes) · [B07 English](papers/02-charged.en.md#twoholes)

对指定局域母模型，N = 2n、N<sub>φ</sub> = p(2n−1)+n−1。能通过 n−1 对系数读出的部分，在 n ≥ 4 时维数是 (9n²−11n+8)/2。下表的核是这次配对读出的核，已经包含在总数里。n = 2, 3 直接由 (B.30)、(B.65)–(B.66) 和 (B.4) 给出。

For the specified local parent take N = 2n, N<sub>φ</sub> = p(2n−1)+n−1. From n = 4 onward the part visible to n−1 pair residues has dimension (9n²−11n+8)/2. The fourth column counts the kernel of that readout, included in the total. For n = 2, 3 use (B.30), (B.65)–(B.66) and (B.4) directly.

| N | 两层像 · CF image | 配对像 · Pair image | 读出核 · Unseen | 总数 · Total | 超出两层 · Extra |
|---:|---:|---:|---:|---:|---:|
| 4 | 11 | — | — | 11 | 0 |
| 6 | 28 | — | — | 28 | 0 |
| 8 | 45 | 54 | 6 | 60 | 15 |
| 10 | 66 | 89 | 11 | 100 | 34 |
| 12 | 91 | 133 | 11 | 144 | 53 |
| 14 | 120 | 186 | 3 | 189 | 69 |
| 16 | 153 | 248 | 0 | 248 | 95 |
| 2n ≥ 16 | C(2n+2,2) | (9n²−11n+8)/2 | 0 | (9n²−11n+8)/2 | 2n(n−3)+C(n−2,2) |

- [series_holes.py](checks/series_holes.py) 用 (B.39)–(B.41) 的符号子式给出四个未配对粒子的上界。对 k = 3、4、5 逐自旋检查。k ≥ 6 时分成八种情况，非零常数项及同号系数覆盖全部 γ ≥ 4/3。The symbolic minors bound the four-single layer spin by spin at k = 3, 4, 5 and exclude it in eight cases covering all k ≥ 6, γ ≥ 4/3.
- [series_poles.py](checks/series_poles.py) 按 (B.42) 检查 p = 1…4、r = 1…5 的极点相消。用行列式独立核对 N = 8、p = 1…3 和 N = 10、12、p = 2 的双点数据。对所有 n 的单点、双点独立性见 (B.46)–(B.56)。The script checks pole cancellation and evaluates the two-point data exactly at the stated finite sizes. Independence in the pair image at all sizes uses the proof in the text.
- [series_jack.py](checks/series_jack.py) 先在 N = 6、8 的全部九个自旋块和独立的单项式计算对比加六体前后的重数，再对[六组整数证书](checks/series_data/) 逐行复核 (B.59)，用非零对角子式验证独立性。将六体矩阵限制在证书给出的向量上，以有理函数域的秩给出任意正整数 p 的核维数下界。其余自旋由配对像和上界夹紧。The program first compares the generic multiplicities with the independent monomial calculation in all nine spin sectors at N = 6 and 8. It then reconstructs exact integer vectors, tests every translation equation and verifies a nonsingular diagonal minor. On these vectors the rank over the rational function field bounds all specialized ranks from above. The certificates supply lower bounds only. Equality uses the separate pair-image and upper-bound proofs.
- [series_charge.py](checks/series_charge.py) 另对 (B.66) 逐项求导，核对 (B.33) 与 (B.64) 的自旋分解到 n = 80。The four-particle determinant is checked symbolically. The character decompositions are compared through n = 80.

| N, L | 选取的 Jack 列数 · Roots | 整数向量 · Vectors | 六体秩 · Rank over ℚ(p) | 保留重数下界 · Lower bound |
|---|---:|---:|---:|---:|
| 10, 1 | 690 | 9 | 2 | 7 |
| 10, 2 | 636 | 7 | 3 | 4 |
| 12, 0 | 4886 | 9 | 3 | 6 |
| 12, 1 | 4787 | 7 | 4 | 3 |
| 12, 2 | 4597 | 18 | 11 | 7 |
| 14, 1 | 35407 | 22 | 16 | 6 |

文件按 N、L 命名，以 XZ 压缩 JSON。第一项给出检查独立性的行号，第二项为逐向量保存的整数数组。程序依照确定的列序和稀疏主元重建未存的坐标，再检验原方程。重建的消元只用于压缩，未把主元数作为核维数。证书依赖 Jack 的基和降阶公式，出处见[文献说明](CITATIONS.md)。

Each XZ-compressed JSON file contains anchor row indices and one array of integer coordinates per vector. Deterministic ordering and sparse elimination reconstruct omitted entries. The pivot count is used only for compression. See [source notes](CITATIONS.md) for the Jack basis and translation identity.

C01 固定与磁通无关的最高权线性条件，要求相应正项逐项湮灭所有充分大的闭壳。C02 允许不同项抵消，要求旋转不变、固定有限体数与相对角动量上限。除标量外，各矩阵元在固定最高权基下沿同一磁通代数函数分支，不另依赖 N。所有充分大的闭壳态都必须是本征态。两种假设各自给出多空穴下界 (B.44)。在这两类更一般的相互作用中，双空穴也只使用 (B.57) 的下界。固定空穴数 Nₕ，维数与普通两层像之比的下极限至少为 (3/2)<sup>Nₕ</sup>。C02 给出的是同能空间，能量可以高于基态。没有推断 Nₕ ≥ 3 时的精确计数。

C01 requires flux-independent highest-weight tests whose positive terms each kill every sufficiently large closed shell. C02 allows cancellations. It assumes rotational invariance and fixed finite cutoffs in body order and relative angular momentum. Apart from a scalar, each entry in fixed highest-weight bases follows one algebraic branch in flux with no separate N dependence. Every sufficiently large closed shell must be an eigenstate. Under either set of hypotheses (B.44) and (B.57) are lower bounds. At fixed hole number Nₕ the dimension ratio to the ordinary image has limit inferior at least (3/2)<sup>Nₕ</sup>. In C02 this is a degenerate eigenspace at possibly positive excitation energy. Exact counting for Nₕ ≥ 3 remains open here.

### 静态消元 · Static elimination

[D01](papers/03-schur.md#elimination) 选取相对导数总次数至 p−1 的两体正项。p = 2 与 TK 的有限球面定标关系见 (D.1) 之后。平面单位为 V<sub>p−1</sub> = 1。改变这些导数的正权重不影响 (D.4) 的核，正谱、长程界和数值采用文中给定的权重。把核识别为两层 CF 投影像要求 N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−p(N−1) ≥ 0。n ≥ 2 时单准空穴有 2n+2 个零模，单准粒子无零模。双空穴维数等于上表第二列。零能处的静态消元没有保留正能本征值的保证。

For the positive two-body contacts of (D.1) and (D.2), the kernel in (D.4) is unchanged if the derivative weights remain strictly positive. The positive-energy estimates and numerical constants refer to the given weights. The finite-sphere conversion to the p = 2 TK convention follows (D.1). Planar units set V<sub>p−1</sub> = 1. Identification with the projected two-level CF image requires N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−p(N−1) ≥ 0. For n ≥ 2 static elimination gives 2n+2 one-hole zero modes, no one-quasiparticle zero mode, and precisely the second column above for two holes. It need not preserve positive eigenvalues of the input Hamiltonian.

- [series_clusters.py](checks/series_clusters.py) 由接触积分构造平面有限矩阵，有理数计算 (D.13) 的正差。列出的命令覆盖 p = 1…8，p = 2 另与原有两个独立脚本比对。The planar cluster calculation uses exact contact and metric matrices. The command above covers p = 1…8 and reproduces the two earlier p = 2 calculations.
- [series_support.py](checks/series_support.py) 检查导引中心数据的维数、四体下界的矩阵恒等式和三体截断处 p = 1…4 的相容性。四体偶、奇极限按 (D.42)–(D.46) 核对 p = 3…12，其中 p ≤ 10 再用直接轨道展开复核。其余 p 由解析界缩成有限个矩阵。The script checks the jet dimensions, the four-body bound and the three-body cutoff at p = 1…4. It evaluates the even and odd limiting widths at p = 3…12 with a second orbital calculation through p = 10. The analytic bound reduces all larger p to this finite comparison.

D04 给出谱宽的下极限。要保证从某个 m 起每个分块都超过一个给定值，还须使用 D07 的有限阈值或 p = 2 的专门估计。对上述平面模型，首个不衰减的不可约谱宽在 p = 1、2 时为五体，在 p ≥ 3 时为四体。2/9 时，m 沿偶、奇子序列的四体谱宽分别趋于 19684/39429、5453/217646。式 (D.24) 的 8/p⁴ 只描述一个特定下界常数。以上结果固定粒子数研究算符的长程性质，对热力学能隙不作判断。

D04 bounds a limit inferior. The explicit pointwise estimates use the finite thresholds of D07 or the separate p = 2 bound. The first persistent connected width is of order five at p = 1, 2 and four at p ≥ 3. At 2/9 the even and odd four-body limits are 19684/39429 and 5453/217646. The asymptotic 8/p⁴ in (D.24) applies to one particular lower bound. These fixed-particle limits give no thermodynamic gap.

五体取 p ≥ 1，四体取 p ≥ 3。[D07 的阈值](papers/03-schur.md#envelopes) 保证自给定 m 起，所有更大的相对次数上谱宽均严格大于对应分簇能量差的一半。两个误差上界的逐项比值由 (D.53) 控制，所有阈值均由上述 series_clusters.py 作有理数比较，未搜索最优值。对 p = 2，原来的 m ≥ 200 结果给出更强的五体下界 0.05787。

Take p ≥ 1 for five bodies and p ≥ 3 for four. The [D07 thresholds](papers/03-schur.en.md#envelopes) guarantee widths strictly above half the respective positive cluster differences for all larger relative degrees. The summand ratios are bounded by (D.53). The cluster script tests the inequalities with rational arithmetic. At p = 2 the original m ≥ 200 bound gives the stronger five-body lower bound 0.05787.

| p | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 四体 · m₄ | — | — | 108 | 130 | 154 | 178 | 202 | 226 |
| 五体 · m₅ | 109 | 159 | 207 | 253 | 299 | 344 | 391 | 438 |

## A08

[中文证明，第一篇第 21–25 节](papers/01-jain.md#squeezing) · [Proof in Paper I, Sections 21–25](papers/01-jain.en.md#squeezing) · [原文第 3 页的根](https://arxiv.org/pdf/0901.2121#page=3) · [Conjecture on p. 4](https://arxiv.org/pdf/0901.2121#page=4)

取 d = ⌊(N+2)/4⌋。第 21 节使用 A02 的全阶下界证明两个空间相等。第 22、23 节从完整聚类核的上界和受挤压空间中的 d 个基矢独立得到计数。第 24 节给出根归一化，固定根系数为一后剩 d−1 个自由参数。第 25 节直接从二至五体条件推出任意粒子组的最优消失阶下界。

All three programs use the Python standard library and exact integer or rational operations. These finite checks do not enter the general proof. In the tables S denotes the squeezed singlet space and K denotes the full clustering kernel. The two orbital counts precede any singlet restriction.

### 直接比较两个空间 · Direct space comparison

[squeezing.py](checks/squeezing.py) 独立枚举任意合法步长、单位步长及前缀支配得到的构型，逐个比较三个集合。对挤压后的基求 L₊ 的有理零空间，将每个解补零到完整基，再逐个代入所有聚类方程。完整 L<sub>z</sub> = 0 扇区的聚类方程还给出匹配的维数上界。L<sub>z</sub> = 1 的核为空，排除了另有正自旋多重态的可能。

The program compares three sets of configurations, solves the raising equations on legal descendants and tests every null vector on the unrestricted local equations. With exterior exponents fixed and internal degree s, the translated terms of degree min(s,c−1) suffice for threshold c. Lower terms follow by differentiation. Fraction-free elimination gives a matching upper bound at L<sub>z</sub> = 0. Every positive-spin multiplet would also contribute at L<sub>z</sub> = 1.

| p | N | N<sub>φ</sub> | L<sub>z</sub> = 0 | Squeezed | dim S | dim K at L<sub>z</sub> = 0 | dim K at L<sub>z</sub> = 1 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 4 | 3 | 5 | 5 | 1 | 1 | 0 |
| 1 | 6 | 6 | 58 | 56 | 2 | 2 | 0 |
| 1 | 8 | 9 | 910 | 799 | 2 | 2 | 0 |
| 2 | 4 | 6 | 5 | 5 | 1 | 1 | 0 |
| 2 | 6 | 11 | 58 | 56 | 2 | 2 | 0 |
| 2 | 8 | 16 | 910 | 799 | 2 | 2 | 0 |
| 3 | 4 | 9 | 43 | 41 | 1 | 1 | 0 |
| 4 | 4 | 12 | 43 | 41 | 1 | 1 | 0 |

### 先取单态再限制支撑 · Singlets before squeezing

[squeezing_spin.py](checks/squeezing_spin.py) 对费米 N = 10、N<sub>φ</sub> = 21 独立计算。完整 L<sub>z</sub> = 0, 1 的维数为 16660, 16608，故单态空间恰有 52 维。程序用下式生成候选列，随后直接检验 L₊ 湮灭和有理秩 52。该验证不要求所选的试探列具备任何一般性。

$$
\sum_{j=0}^{60}\frac{(-1)^j}{j!(j+1)!}\,L_-^j L_+^j.
$$

Of the 16,660 Slaters, 13,313 are legal descendants including the root. On a certified full basis of 52 singlets the 3,347 excluded coefficients have rank 49. A fixed sample picks a minor. The program certifies rank over the rationals and tests all three independent solutions on **all** excluded rows. Thus dim S = 3. This calculation uses no clustering condition.

### 构型计数与图基底 · Orbital counts and graph basis

| p | N | N<sub>φ</sub> | L<sub>z</sub> = 0 | Squeezed |
|---:|---:|---:|---:|---:|
| 2 | 10 | 21 | 16,660 | 13,313 |
| 2 | 12 | 26 | 332,578 | 244,546 |
| 2 | 14 | 31 | 7,040,196 | 4,811,608 |
| 2 | 16 | 36 | 155,484,150 | 99,608,768 |

上表由前缀和动态规划得到。N = 16 两项与[原论文第 4 页](https://arxiv.org/pdf/0901.2121#page=4)一致。N = 12、14、16 没有在此直接对挤压空间求 L₊ 的秩。

[squeezing_graph.py](checks/squeezing_graph.py) tests all vertex subsets and all allowed h for even N from 4 through 14. For each graph it evaluates the signed coincidence formula at one distinct integer choice of centers and singles. At N ≤ 8 it sums all permutations. At N = 10, 12, 14 it enumerates all possible zero-edge matchings and all assignments of centers and singles, counting pair swaps with multiplicity. Separately it sums all root-compatible orders by subset recursion through N = 20, without assuming the sign-reversing involution. At h ≥ 2 the unsigned count is positive and the signed count is zero in every tested case.

上述三个检验分别针对两个空间的关系、原问题的独立计数和显式基矢的构造。任意粒子数的结论以一般证明为依据。

## Rotation

[A09 中文，第 26–28 节](papers/01-jain.md#rotation) · [A09 in English, Sections 26–28](papers/01-jain.en.md#rotation) · [rotation.py](checks/rotation.py)

A06 按不可约多重态计数。A09 在一个极点取固定总次数的**整组系数**，再旋转平均，所得单个正算符能同时排斥多个多重态。取 N = 2n，增加 h 个磁通量子。闭壳 h = 0 时，n ≥ 3 用六体，n = 2 用四体。对 h ≥ 0，n ≥ 4+5h 足以保证六体检验与原模型等核。一般结论由正文证明。

A06 counts irreducible multiplets. A09 takes a whole vector of coefficients at one total degree at a pole and averages the positive test over rotations. One operator can therefore exclude many multiplets. For N = 2n at closure the construction uses six particles for n ≥ 3 and four for n = 2. With h ≥ 0 additional flux units, n ≥ 4+5h suffices for the six-body test to preserve the original kernel. The proof is in the manuscript.

复算取 p = 2。程序按置换直接展开 Δ₆² 和两列行列式，核对升算符与六体泛函，再对超过逐元次数上限的系数消元。对 H，先按二至五体条件筛选 Slater 列，再解最高权方程并在 m = 33 处加入六体泛函。对旋转平均算符 B，程序用相邻权空间的维数差计算多重态重数。

For p = 2 the script expands Δ₆² and both operator determinants by permutations. It checks the raising operator and six-body functional and eliminates coefficients above the individual cap. For H it filters Slater columns by the lower-body orders, solves the highest-weight equations and appends the six-body row at m = 33. For B it counts multiplets by differences of adjacent weight dimensions.

| N | N<sub>φ</sub> | 截断后允许的 m = 33 方向 · Allowed directions | dim ker H | dim ker B |
|---:|---:|---:|---:|---:|
| 6 | 11 | 1 | 1 | 1 |
| 6 | 12 | 2 | 28 | 36 |

N = 6、N<sub>φ</sub> = 12 的两个核不同。第 28 节给出一个通过 B 而违反三体条件的显式多项式。N = 12、N<sub>φ</sub> = 26 时，六体权空间的维数为 163（次数 32）和 199（次数 33），所以 B 排斥 163 + (199−163−2) = 197 个多重态。A06 同一体系的清单共四个。这里统计局域多重态，每个方向只数一次。

At N = 6 and N<sub>φ</sub> = 12 the kernels differ. Section 28 exhibits a polynomial that passes B and violates the triple condition. At N = 12 and N<sub>φ</sub> = 26 the six-particle weight dimensions are 163 and 199 at degrees 32 and 33. Thus B excludes 163 + (199−163−2) = 197 local multiplets, compared with four in A06. Each multiplicity direction counts once.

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

在仓库根目录运行以下命令，可将六张表另外生成到本地目录。每行的权重已经含有球面内积，乘的是式 (83) 的除阶乘偏导。Z 是整组的范数平方，只使用一次。表中零系数也保留。同一 (N<sub>φ</sub>,k) 分组的各行合起来表示同一个方向。p = 2 的三至六体算符与精简模型逐项相等，与式 (24) 的完整模型在正耦合下等核。

Regenerate all six tables in a separate directory with the command below. Entries multiply the divided derivatives in Eq. (83) and already include the spherical metric. Apply Z once per multiplet. Each (N<sub>φ</sub>,k) group gives one direction. The contact integrals reproduce the reduced interaction. For positive couplings its kernel equals that of the full model in Eq. (24).

~~~sh
python -B checks/jain_contact.py --out logs/tables 6 11 12 16 21 26
~~~

| N<sub>φ</sub> | [表 · Table](checks/contact_tables/) | 六体非零有序系数 / 总数 · Nonzero six-body entries / total |
|---|---|---|
| 6 | [TSV](checks/contact_tables/derivatives_F6.tsv) | 无六体项 · absent |
| 11 | [TSV](checks/contact_tables/derivatives_F11.tsv) | 58 / 58 |
| 12 | [TSV](checks/contact_tables/derivatives_F12.tsv) | 87 / 88 |
| 16 | [TSV](checks/contact_tables/derivatives_F16.tsv) | 170 / 170 |
| 21 | [TSV](checks/contact_tables/derivatives_F21.tsv) | 197 / 197 |
| 26 | [TSV](checks/contact_tables/derivatives_F26.tsv) | 199 / 199 |

独立读表程序覆盖 N<sub>φ</sub> = 6、11、12 的 6505 个 Slater 基矢，其中 1155 个总次数不足，其余 5350 个直接计算二项式行列式。配对见证的核对范围为 1 ≤ p ≤ 50。这里 p = 2 的四项最小性要求固定正投影清单及从 N = 4 开始的所有闭壳，和 A05 的充分大闭壳体数下界有不同的假设。

The independent table check covers 6505 Slater inputs at N<sub>φ</sub> = 6, 11, 12. Of these, 1155 have insufficient degree and 5350 are tested by direct binomial determinants. Pairing witnesses are checked for 1 ≤ p ≤ 50. The p = 2 four-term lower bound concerns a fixed list of positive projectors working from N = 4 onward. A05 instead bounds body order on sufficiently large shells, allowing signed terms.

## Orbital checks

[有限轨道切割](papers/08-laughlin-oes.md#bound) · [Orbital entanglement counting](papers/08-laughlin-oes.en.md#bound)

| 检验 · Check | 覆盖 · Coverage |
|---|---|
| Orbital ranks · 分块秩 | m = 2, N = 2…9 and m = 3, N = 2…8, all cuts with nonempty groups. Largest sizes give 492 and 399 nonzero bounds, respectively, all saturated. 另查 m = 4 至 N = 5，m = 5 至 N = 4，只检验上界。 |
| Eq. (26) · 行列式 | 28 rational specializations with 2 ≤ n ≤ 8. 核对式 (26) 左侧以 Vandermonde 行列式归一化后的值。 |
| Eq. (31) · 商环 | 18 matching cuts. All 2 ≤ n ≤ 6 and n = 7 with a ≤ 3. 超出 ab 的项也检查。 |
| Eqs. (43), (51)–(55) · 递推 | Matching cuts for 2 ≤ n ≤ 9 through h = min(a(n−1), ab+2). 27776 recurrence and boundary checks. |

这些测试不对所有 m 断言等号。解析证明覆盖的切割以轨道 0 开始，单次分成两侧。The equality proof covers m = 2 and 3 for every finite size, with a single cut in the ordered orbitals. It gives no entanglement energies.

## Holes

[F03 中文](papers/02-charged.md#manyholes) · [F03 English](papers/02-charged.en.md#manyholes) · [F04 中文](papers/03-schur.md#particlesupport) · [F04 English](papers/03-schur.en.md#particlesupport)

球面取 p ≥ 1，s,h 为非负整数，N = 2s+h+4，μ = s+h。表中前三列态数依次为只在上层挖洞的投影像、两层任意挖洞的投影像、先取任意多项式系数的一阶行再限制电子逐元次数 的空间 W。最后一列 Z 才是第一篇二至六体条件的完整核。

Take integer p ≥ 1 on the sphere, s,h ≥ 0, N = 2s+h+4 and μ = s+h. The first two counts refer to holes in the upper level alone and in either level. W is the space of unrestricted first-order rows after imposing the degree cap on the output. Z is the full kernel of the local parent in I.

| h | s | N | Lowest · 最低 | Both · 两层 | W | Z | Complete count · 完整计数 |
|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | 2 | 9 | 6 | 10 | 12 | 12 | B03 |
| 2 | 1 | 8 | 15 | 45 | 54 | 60 | B06, B07 |
| 2 | 5 | 16 | 45 | 153 | 248 | 248 | B07 |
| 3 | 15 | 37 | 1330 | 9880 | 25425 | 25425 | F03 |

式 (F.3) 在以上整个参数范围内给出 W 的维数。式 (F.4) 在 s ≥ S(h) 时证明 W = Z。S(0)、S(1)、S(2) 分别为 0、2、5。h ≥ 3 时可取 S(h) = max{6h−3, 2h+3+⌊(h−1)²/8⌋}。这个阈值只给充分条件。八电子双空穴低于阈值，W 在两层像外给 9 个方向，Z 在 W 外另有 6 个。后一差额由两个维数相减得到。

Equation (F.3) counts W throughout this range. By (F.4), W = Z if s ≥ S(h), with S(0), S(1), S(2) equal to 0, 2 and 5. For h ≥ 3 a sufficient value is S(h) = max{6h−3, 2h+3+⌊(h−1)²/8⌋}. At eight particles and two holes, W contributes nine states beyond the two-level image and Z contributes six more beyond W. This follows by subtraction. The threshold alone does not decide equality at smaller sizes.

```sh
python -B checks/holes/count.py 1 2
python -B checks/holes/count.py 15 3
```

- [count.py](checks/holes/count.py) 无参数时逐个核对 42 组 (s,h) 的旋转权重、两个中心上的插值与积分、以及到 h = 100 的阈值不等式。加参数 s h 时输出 W 的角动量分解，并检查是否适用式 (F.4)。这些计算不对整个 N 粒子哈密顿量作数值对角化。
- [particle.py](checks/support/particle.py) 以整数矩阵模素数的非零子式核对两色分块的秩，并单独计算保留侧投影。F04 使用整个子空间的约化支撑。支撑相同允许非零本征值不同，也没有要求子空间中每个纯态都具有同一支撑。
- [脚本说明](checks/support/README.md) 与 [regularize.py](checks/support/regularize.py) 独立检验第三篇可去极点构造的消去关系和次数界。F04 的有限体数界只要求逐项半正定，允许逐尺寸选系数。C01 与 C02 则从闭壳出发，另有跨磁通的假设。
- Without arguments, [count.py](checks/holes/count.py) compares full rotation weights for 42 choices of (s,h), checks two-center interpolation and integration, and tests the threshold inequalities through h = 100. With arguments s h it prints spin multiplicities for W and reports whether (F.4) applies. These are algebraic checks, with no diagonalization of the full N-particle Hamiltonian.
- [particle.py](checks/support/particle.py) certifies ranks of finite two-component blocks by modular minors and checks projection on the retained side separately. Equal supports of subspaces leave their nonzero reduced eigenvalues undetermined. Individual pure states can have smaller support.
- The [check notes](checks/support/README.md) and [regularize.py](checks/support/regularize.py) test cancellations and degree caps in the removable-pole construction of III. F04 allows size-dependent positive terms. C01 and C02 start from closed shells and impose separate conditions across fluxes.

## Torus

[G01 中文](papers/04-torus.md#torus) · [G01 English](papers/04-torus.en.md#torus) · [G04 中文](papers/04-torus.md#pinning) · [G04 English](papers/04-torus.en.md#pinning)

固定电子扭转，取偶数 p ≥ 2、D = 2p+1、b ≥ 3 及 h ≥ 0。环面每层轨道数 m = b+h，粒子数 N = 2b+h，磁通 N<sub>φ</sub> = pN+m。固定位置时核维数为 D。将位置任意改变再取线性张成，所得维数等于 (N<sub>φ</sub>/m) C(m,h)。例如 p = 2、b = 3、h = 2 时，N = 8、m = 5、N<sub>φ</sub> = 21，两种计数分别为 5 和 42。42 是去掉钉扎后的维数下界。

Fix electronic twists and take even p ≥ 2, D = 2p+1, b ≥ 3 and h ≥ 0. Each level has m = b+h orbitals, N = 2b+h and N<sub>φ</sub> = pN+m. A prescribed set of pins leaves D states. The linear span as positions vary has dimension (N<sub>φ</sub>/m) C(m,h). At p = 2, b = 3 and h = 2 the system has N = 8, m = 5 and N<sub>φ</sub> = 21. The two dimensions are 5 and 42. The latter is a lower bound for the unpinned kernel.

[verify.py](checks/torus/verify.py) 用有理数检查 90 项局域投影等式及电子系数，比较 24,406 组次数型与降磁通方向。它还以 p = 2, 4, 6，b = 3, 4, 5，h = 0,…,4 比较配对递推和闭式。h > 0 时再独立枚举 Fourier 指标的置换轨道。一般性的上、下界以及电子态的非零性见第六篇证明。

[verify.py](checks/torus/verify.py) checks 90 local projection identities and electronic coefficients over the rationals, with 24,406 tests of degree forms and directions at lower flux. For p = 2, 4, 6, b = 3, 4, 5 and h = 0,…,4 it compares the paired recursion with the closed form. It also enumerates Fourier orbits for h > 0. The general bounds and nonvanishing of the projected states are proved in VI.

## Scope by result · 本批核验的边界

- **[B08](papers/02-charged.en.md#filtration) and [B09](papers/02-charged.en.md#eightcf).** The fixed-hole theorem uses an analytic filtration. The eight-electron statement has its own finite certificate. The modular step selects probes. Projected-amplitude ranks use rational arithmetic and reproduce 45 → 54 → 59 → 60. No eight-electron equality is extrapolated to larger shells.
- **[G02–G03](papers/02-charged.en.md#freetorushole), [G05 and I01–I04](papers/04-torus.en.md#layers).** The exclusion at level Λ₂ allows a discrete exceptional set of shapes. The response script checks algebra and local specializations. Transport requires the analytic estimates with the finite-volume adiabatic limit taken first. The exchange result fixes a path. The pinned two-defect theorem does not count the whole unpinned kernel.
- **[F05–F07](papers/05-edge.en.md#window), [H03](papers/05-edge.en.md#diskbound).** The full particle support, polar window and low-order ranks have different quantifiers. For F05 take the sphere sufficiently large at each fixed window. For F07 fix the offset and match the orbital boundary. Rank equality does not assert orthogonality of branches.
- **[H01, H04–H06](papers/06-pairing.en.md#interpolation).** Independent rational evaluation of the twelve-electron determinant checks a local step. Passing to positive bulk energy and to both geometries requires the local-occupation and thermodynamic-limit proofs. The cusp concerns an independent four-body field.
- **[J01–J02](papers/07-gap.en.md#gap).** The checks use finite polynomials and also floating-point elliptic sums. No fits enter the gap bounds. Only the listed six-body endpoints are covered.
- **[E04–E05](papers/08-laughlin-oes.en.md#oddranks).** Exact finite ranks supplement the general proof. For the higher odd exponents retain 2 ≤ ℓ ≤ N−1 consecutive polar orbitals.

内部红方复核分开处理试探态的构造、核的上界、有限维秩证书和大体系估计。八电子的最后一个单态只按该尺寸报告。环面 Λ₂ 的排除保留离散例外集，固定扭转下任意初态的泵送估计须满足相应钉扎条件。交换结论限于指定路径。配对点的两个钉扎缺陷不用于推断未钉扎核的维数。

固定轨道窗的体数下界先固定窗宽，再取足够大的球面。十二电子行列式的有理复算检验局部代数，体结论另用局部占据估计和热力学极限证明。两个端点脚本包含浮点求和，一般闭隙上界来自解析证明。三体 Gaffnian 和物理 Jain 点均未据此判定。更高奇数 Laughlin 指数只在所列轨道窗内给出等号。

## Reading and building · 阅读与编译

[English guide](pdf/overview-en.pdf) · [中文导读](pdf/overview-zh.pdf) · [Collected papers](pdf/FQHE-en.pdf) · [中文合订本](pdf/FQHE-zh.pdf)

Both editions include the main physics and proof appendices. In a collected PDF, each of the twelve opening pages links to a paper through its title and to individual derivations through the ID strip. The upper left header returns to the corresponding opening page. Printed page numbers remain local to each paper.

合订本前十二页是物理导读，点击标题进入该篇，点击下方编号进入相应证明。正文左上角返回本篇导读。页脚保留单篇页码。独立导读只含十二页摘要，按编号查命题及证明请用[成果索引](RESULTS.md)。

| Paper | English LaTeX | 中文 LaTeX |
|---|---|---|
| I | [Exact local parent Hamiltonians for fully projected two-level Jain states](papers/01-jain/en.tex) | [完全投影两层 Jain 态的精确局域母哈密顿量](papers/01-jain/zh.tex) |
| II | [Three-level Jain parents and their minimum interaction order](papers/jain-three/en.tex) | [三层 Jain 母哈密顿量与最小体数](papers/jain-three/zh.tex) |
| III | [Charged sectors and composite fermions in Jain parent models](papers/02-charged/en.tex) | [Jain 母模型的带电激发与复合费米子构型](papers/02-charged/zh.tex) |
| IV | [The locality cost of exact Landau-level projection](papers/03-schur/en.tex) | [完全投影与局域相互作用的代价](papers/03-schur/zh.tex) |
| V | [Edge zero modes and entanglement ranks of Jain states](papers/05-edge/en.tex) | [Jain 态的边缘零模与纠缠秩](papers/05-edge/zh.tex) |
| VI | [Twist response, pinning and transport on the torus](papers/04-torus/en.tex) | [环面上的扭转响应、准空穴钉扎与输运](papers/04-torus/zh.tex) |
| VII | [Excess zero modes and gapless excitations at 3/7](papers/torus-three/en.tex) | [3/7 母模型的额外零模与闭隙](papers/torus-three/zh.tex) |
| VIII | [Pairing coexistence and bulk energy under a six-body contact](papers/06-pairing/en.tex) | [六体接触相互作用下的配对共存与体能量](papers/06-pairing/zh.tex) |
| IX | [Gap closure at two endpoints of a six-body Jain family](papers/07-gap/en.tex) | [两层 Jain 插值中两个六体端点的闭隙](papers/07-gap/zh.tex) |
| X | [Orbital entanglement counting and minimum interaction order for Laughlin states](papers/08-laughlin-oes/en.tex) | [Laughlin 态的轨道纠缠计数与最低相互作用体数](papers/08-laughlin-oes/zh.tex) |
| XI | [Local Parent Hamiltonians and Composite-Fermion Excitations of Jain–Kamilla and Hard-Core Projected States](papers/jk-two/en.tex) | [两层 Jain 态的投影、局域母哈密顿量与复合费米子激发](papers/jk-two/zh.tex) |
| XII | [Projection Rules and Local Parent Hamiltonians for Higher-Level Jain States](papers/jk-higher/en.tex) | [高层 Jain 态的投影与局域母哈密顿量](papers/jk-higher/zh.tex) |

Each LaTeX file builds independently. The new computational derivations are indexed in the [technical supplement](supplement/README.md). With XeLaTeX, ctex, amsmath, amsthm, mathtools, mathrsfs and Chinese fonts installed, run `xelatex en.tex` or `xelatex zh.tex` in the paper directory at least twice. Repeat until the cross-references stabilize. The [initial Markdown drafts](source/) of I–IV are historical snapshots. Edit the TeX sources above.

每个文件都含完整的导言区、首页结论和正文。安装 XeLaTeX、ctex、amsmath、amsthm、mathtools、mathrsfs 和中文字体后，在单篇目录中运行 `xelatex zh.tex` 或 `xelatex en.tex`，至少编译两遍，直至交叉引用稳定。最初三篇的[原 Markdown 稿](source/)仅作存档，当前版本以 TeX 为准。

The [build script](checks/build.py) adds links from the summary to the main text and proofs, remaps the equation links in the collected volumes, renders the online pages and records build details in `logs/`. Run it at the repository root. A full build also regenerates both guides, both collected volumes, the README, the results index, the projection guide and the offline reader.

[编译脚本](checks/build.py) 给单篇 PDF 添加从结论到证明的跳转，按合订本页码重建已有的公式链接，生成在线正文和逐页预览，并将编译记录写入 `logs/`。在仓库根目录执行以下命令可全量重建，包括双语导读、合订本、仓库首页、成果索引、投影导读和离线阅读页。

```sh
python -m pip install pymupdf pillow
python -B checks/build.py
```

To rebuild both editions of Paper I or just the Chinese edition of Paper III, use the corresponding command below. A partial build updates only the selected papers. Run a full build before publishing.

下面两条命令分别编译第一篇的中英两版和第三篇的中文版。单篇编译只更新选中的稿件与预览，发布前请全量编译。

```sh
python -B checks/build.py 01-jain
python -B checks/build.py 02-charged --lang zh
```

When revising a result, update both TeX files and the [online result index](checks/results.txt). Assign its stable ID in [the paper map](checks/papers.json). Its section keys match the first argument of `\papersection` in each edition. When a proof starts elsewhere, record that section in the [proof map](checks/proof_sections.json).

修改结论时，请同步更新两份 TeX 稿和[在线结论表](checks/results.txt)。表中的章节标识对应两版 `\papersection` 的第一个参数。 [篇目表](checks/papers.json) 分配编号并提供两种语言的物理摘要。命题与证明分节时，在[证明入口表](checks/proof_sections.json)填写证明起始节。全量构建核对编号的唯一归属及两种语言的书签顺序。

## Scope of checks

For the earlier articles, run the 43 Python checks above with assertions enabled. Some finite rank arguments in B06 and B07 use the exact certificates listed under [Series](#series). For I the scripts check the symbolic six-body normal, selected identities of the parameter curve and the local generators in A05, the reduced directions and the contact operators. [A08](#a08) compares two constructions of the squeezed singlets, checks their relation to the full kernel and tests the explicit graph basis. For III they also check the degree-18 coefficients, the spin counts and rational row constructions. For IV they reconstruct the planar matrices, independently recover the exact contact value 54130344250743 / 935358180945625, and check the long-range bounds and the two four-body limits. For X the checks compare orbital ranks, determinants and quotient-ring relations. For III, IV and VI see [Holes](#holes) and [Torus](#torus) for the exact scope of the tests. The CSV for IV samples the envelope. Its extension to all larger angular momenta uses the monotonicity argument in D04.

[A09](#rotation) checks the capped determinant columns and the six-particle counterexample. The scripts check selected algebraic identities and exact arithmetic. The general dimension bound, cross-flux argument, injectivity and asymptotic estimates require review of the proofs. The collection has no whole-paper formal verification.
