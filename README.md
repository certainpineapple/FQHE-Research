# FQHE Research · 分数量子霍尔研究

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

## Overview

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

The entries are nested dimensions. C(a,b) denotes a binomial coefficient. One extra flux at fixed even N creates two holes. 各列为空间维数，从左到右逐层包含。C(a,b) 表示二项式系数。固定偶数粒子数，闭壳加一个磁通产生两个空穴。

**[Lean 4](lean/COVERAGE.md)** · This repository includes complete Lean proofs for **5 of 32 results**. 本仓库列出的 **32 项成果**中，以下 **5 项**已公开完整的 Lean 证明。

| ID | Result | 结论 | Integer parameters · 整数参数范围 |
|---|---|---|---|
| [A01](lean/COVERAGE.md#a01) | Unique densest zero mode | 唯一最密零模 | N = 2n ≥ 4, p ≥ 1 |
| [A02](lean/COVERAGE.md#a02) | Full clustering kernel | 聚类约束的完整核 | N = 2n ≥ 4, p ≥ 1 |
| [A03](lean/COVERAGE.md#a03) | Rank of the six-body constraint | 六体条件的秩 | N = 2n ≥ 6, p ≥ 1 |
| [A04](lean/COVERAGE.md#a04) | Selected amplitudes | 指定构型的振幅 | N = 2n ≥ 6, p, q ≥ 1 |
| [B01](lean/COVERAGE.md#b01) | Injectivity on two levels | 两层投影的单射性 | p ≥ 1, N<sub>φ</sub><sup>∗</sup> ≥ 0, N ≥ N<sub>φ</sub><sup>∗</sup>+4 |

## Papers · 研究稿

**Six papers in English and Chinese** · [Reading guide](pdf/overview-en.pdf) · [Collected papers](pdf/FQHE-en.pdf) · [References](CITATIONS.md) · [Checks](VERIFICATION.md)

**六篇中英文研究稿** · [六页导读](pdf/overview-zh.pdf) · [中文合订本](pdf/FQHE-zh.pdf) · [文献与范围](CITATIONS.md) · [复算与编译](VERIFICATION.md)

| Paper | English PDF | 中文 PDF | Online · 在线阅读 | LaTeX |
|---|---|---|---|---|
| I | [Exact six-body parent Hamiltonians for the two-level Jain sequence](pdf/01-jain.en.pdf) | [两层 Jain 序列的精确六体母哈密顿量](pdf/01-jain.pdf) | [English](papers/01-jain.en.md) · [中文](papers/01-jain.md) | [EN](papers/01-jain/en.tex) · [中文](papers/01-jain/zh.tex) |
| II | [Charged excitations and local constraints for the fully projected Jain state](pdf/02-charged.en.pdf) | [完全投影 Jain 态的带电激发与局域约束](pdf/02-charged.pdf) | [English](papers/02-charged.en.md) · [中文](papers/02-charged.md) | [EN](papers/02-charged/en.tex) · [中文](papers/02-charged/zh.tex) |
| III | [Landau-level elimination and long-range many-body pseudopotentials](pdf/03-schur.en.pdf) | [高朗道能级消元与多体赝势的长程尾部](pdf/03-schur.pdf) | [English](papers/03-schur.en.md) · [中文](papers/03-schur.md) | [EN](papers/03-schur/en.tex) · [中文](papers/03-schur/zh.tex) |
| IV | [Orbital entanglement counting for Laughlin states on finite spheres](pdf/04-laughlin-oes.en.pdf) | [有限球面 Laughlin 态的轨道纠缠谱计数](pdf/04-laughlin-oes.pdf) | [English](papers/04-laughlin-oes.en.md) · [中文](papers/04-laughlin-oes.md) | [EN](papers/04-laughlin-oes/en.tex) · [中文](papers/04-laughlin-oes/zh.tex) |
| V | [Quasihole counting and particle cuts for fully projected two-level Jain states](pdf/05-holes.en.pdf) | [完全投影两层 Jain 态的多空穴计数与粒子切割](pdf/05-holes.pdf) | [English](papers/05-holes.en.md) · [中文](papers/05-holes.md) | [EN](papers/05-holes/en.tex) · [中文](papers/05-holes/zh.tex) |
| VI | [Densest zero modes and pinned holes for fully projected two-level Jain states on a torus](pdf/06-torus.en.pdf) | [环面上完全投影两层 Jain 态的最密零模与空穴钉扎](pdf/06-torus.pdf) | [English](papers/06-torus.en.md) · [中文](papers/06-torus.md) | [EN](papers/06-torus/en.tex) · [中文](papers/06-torus/zh.tex) |

[Human and AI contributions · 贡献说明](AI_CONTRIBUTIONS.md) — ChatGPT contributed to the derivations and writing. These working papers are open for review. 本辑为供复核的研究稿，ChatGPT 参与了推导与写作。

## Results

Result IDs stay with the claims across revisions, so the numbering may have gaps. Each result links to the proof in both languages. C(a,b) denotes a binomial coefficient. The first six pages of each collected PDF form a clickable index. 编号跟随结论保留，可能不连续。每项均可跳至中英文推导。C(a,b) 表示二项式系数。合订本前六页可点击跳转。

**I–III** · N<sub>φ</sub> = 2Q is the spherical flux, N<sub>φ</sub><sup>∗</sup> = 2Q<sup>∗</sup> = N<sub>φ</sub>−p(N−1) the effective flux and N<sub>φ,0</sub> = p(2n−1)+n−2 the reference flux for a closed shell of 2n particles. For a group of k particles in the LLL, J is the group angular momentum, M its magnetic quantum number and m = kQ−J the relative angular momentum.

前三篇用 N<sub>φ</sub> = 2Q 表示球面磁通，N<sub>φ</sub><sup>∗</sup> = 2Q<sup>∗</sup> = N<sub>φ</sub>−p(N−1) 表示有效磁通，N<sub>φ,0</sub> = p(2n−1)+n−2 表示 2n 粒子的闭壳参考磁通。最低朗道能级内，k 粒子组的总轨道角动量为 J，磁量子数为 M，相对角动量为 m = kQ−J。

### I · Two-level Jain sequence · 两层 Jain 序列

**[Interaction · 相互作用](papers/01-jain.md#functional)**　[English](papers/01-jain.en.md#functional)

For k = 2, 3, 4, 5 exclude m below (p−1, 3p−1, 6p, 10p+1), respectively. At k = 6 impose the following condition at m = 15p+3 with Eq. (16) defining the coefficients. 二至五体排斥上述阈值以下的所有通道。六体只在 m = 15p+3 施加下式，系数定义见式 (16)。

> (3p+1)² a₁₁ + (9p³+43p²+19p+1) a₀₁ − 4(p−1)²(2p+1) a₀₀ = 0

[A06](papers/01-jain.en.md#reduction) counts individual multiplets. At 2/5, N = 12, the single averaged test in A09 excludes 197 of them. The reduced model uses four. [Contact operators](papers/01-jain.en.md#contact) · [Coefficient tables](checks/contact_tables/) · [Checks](VERIFICATION.md#rotation)

[A06](papers/01-jain.md#reduction) 逐个计数多重态。2/5、N = 12 时，A09 的单个平均算符排斥 197 份多重态，精简模型只需四份。[接触算符](papers/01-jain.md#contact) · [任意 p 的系数表](checks/series_contact.py) · [复算](VERIFICATION.md#rotation)

| ID | English | 中文 |
|---|---|---|
| A01 · [Lean](lean/COVERAGE.md#a01) | [**Unique densest zero mode**](papers/01-jain.en.md#parent) · On the sphere with N = 2n ≥ 4 and integer p ≥ 1, the fully projected two-level Jain state is the unique zero mode at flux N<sub>φ</sub> = p(N−1)+n−2. No zero mode exists below N<sub>φ</sub>. Even p gives fermions and odd p gives bosons. | [**唯一最密零模**](papers/01-jain.md#parent) · 球面上 N = 2n ≥ 4，p 为正整数。磁通 N<sub>φ</sub> = p(N−1)+n−2 时，完全投影的两层 Jain 态是唯一零模。更低磁通无零模。偶 p 为费米子，奇 p 为玻色子。 |
| A02 · [Lean](lean/COVERAGE.md#a02) | [**Full clustering kernel**](papers/01-jain.en.md#clustering) · At the target flux, the two- through five-body constraints leave exactly floor((N+2)/4) singlets. The projected states at integer q ≥ 1, rescaled by Δ to the power p−q, span this kernel. All higher clustering bounds of the same sequence leave it unchanged. | [**聚类约束的完整核**](papers/01-jain.md#clustering) · 在目标磁通，二至五体约束恰好留下 floor((N+2)/4) 个旋转单态。它们由各正整数 q 的投影态乘以 Δ 的 p−q 次幂张成。加入同一系列的全部重合阶下界也不会缩小这个空间。 |
| A03 · [Lean](lean/COVERAGE.md#a03) | [**Rank of the six-body constraint**](papers/01-jain.en.md#geometry) · Let d = floor((N+2)/4). For N ≥ 6 the dual consists of polynomials of degree at most d satisfying 2f′(0)+nf(0) = 0. Six-body measurements span precisely the subspace with f(3+1/p) = 0 and hence have rank d−1. | [**六体条件的秩**](papers/01-jain.md#geometry) · 取 d = floor((N+2)/4)。当 N ≥ 6 时，候选空间的对偶由次数至多 d、满足 2f′(0)+nf(0) = 0 的多项式表示。六体测量恰好张满 f(3+1/p) = 0 的子空间，秩为 d−1。 |
| A04 · [Lean](lean/COVERAGE.md#a04) | [**Selected amplitudes**](papers/01-jain.en.md#transfer) · For any p,q ≥ 1 and n ≥ 3, two 2 × 2 matrices give all root-normalized R,S word amplitudes of Eq. (7). The target has q = p. This covers only the specified paired exponents. | [**指定构型的振幅**](papers/01-jain.md#transfer) · 任意 p,q ≥ 1、n ≥ 3，式 (7) 的 R、S 串由两个 2 × 2 矩阵给出，目标态取 q = p。仅限指定成对指数，按根系数归一化。 |
| A05 | [**Six-body minimality at fixed cutoff**](papers/01-jain.en.md#minimality) · Fix an integer p ≥ 1 and a relative angular momentum cutoff T. On every sufficiently large closed shell, any rotationally invariant interaction of order at most five having the projected Jain state as an eigenstate gives the same energy to all ⌊(N+2)/4⌋ singlets of A02. The coefficients may have either sign and vary independently with size. With a common cutoff, six bodies suffice to make the target a nondegenerate eigenstate for T ≥ 15p+3. Below that value no body order suffices. | [**固定截断下六体最小性**](papers/01-jain.md#minimality) · 固定正整数 p 和相对角动量上限 T。对每个充分大的闭壳层，若旋转不变、最高五体的相互作用以投影 Jain 态为本征态，同能空间必包含 A02 的全部 ⌊(N+2)/4⌋ 个单态。允许正负抵消和逐尺寸选取系数。各体数共同截断时，T ≥ 15p+3 时用六体即可使目标态成为非简并本征态。低于该值时任何体数都不够。 |
| A06 | [**Minimum equal-kernel list**](papers/01-jain.en.md#reduction) · At every flux the pair exclusions and one multiplet each at 3p−3, 6p−2, 10p and 15p+3 give the same kernel. Matching all kernels from two through six particles at one N<sub>φ</sub> ≥ 5p+1 requires exactly ⌊(p−1)/2⌋+4 positive multiplet projectors. Section 14 gives separate hypotheses for uniqueness on closed shells alone. | [**等核模型的最少项数**](papers/01-jain.md#reduction) · 保留原二体排斥及三至六体在 3p−3、6p−2、10p、15p+3 各一个多重态，任意磁通等核。在同一 N<sub>φ</sub> ≥ 5p+1 同时匹配二至六粒子的核，最少需 ⌊(p−1)/2⌋+4 个正投影多重态。只要求闭壳唯一时，另见第 14 节的条件。 |
| A07 | [**Explicit local contact operators**](papers/01-jain.en.md#contact) · For every integer p ≥ 1, contact derivatives reproduce the reduced operator on the full LLL. Retain the pair terms and use orders 3p−3, 6p−2, 10p, 15p+3. The full and reduced models can have different positive spectra. | [**显式局域接触算符**](papers/01-jain.md#contact) · 对每个正整数 p，接触导数在整个最低朗道能级逐项还原精简算符。保留二体项，另用 3p−3、6p−2、10p、15p+3 阶导数。完整模型与精简模型的非零谱可以不同。 |
| A08 | [**Singlets squeezed from the Jain root**](papers/01-jain.en.md#squeezing) · On every closed shell the singlets dominated by the Jain root form exactly the clustering kernel of A02. At p = 2 this proves the 2009 counting conjecture of Regnault, Bernevig and Haldane. Graph polynomials indexed by the maximum number of pairs give an independent proof and an explicit basis. | [**Jain 根构型下的受挤压单态**](papers/01-jain.md#squeezing) · 任意闭壳层上，Jain 根支配的旋转单态空间恰等于 A02 的聚类核。取 p = 2 即证 Regnault、Bernevig 与 Haldane 的 2009 年计数猜想。按最多配对数构造的图多项式给出独立证明及一组显式基。 |
| A09 | [**Rotational averaging at fixed total degree**](papers/01-jain.en.md#rotation) · One test collects all coefficients at the chosen degree and can penalize many multiplets. At closure N = 2n, n ≥ 3, the rotational average at six-body degree 15p+3 has the kernel of A01. Use four bodies at degree 6p for n = 2. With h extra flux units, n ≥ 4+5h suffices. At p = 2, n = 3, h = 1 the dimensions are 36 and 28. | [**固定总次数的旋转平均**](papers/01-jain.md#rotation) · 固定总次数的检验收集该次数的全部系数，可排斥多个多重态。闭壳 N = 2n、n ≥ 3 时，六体次数 15p+3 的旋转平均与 A01 等核。n = 2 用四体次数 6p。多加 h 个磁通时，n ≥ 4+5h 足够。p = 2、n = 3、h = 1 时两核维数为 36 和 28。 |

### II · Charged sectors of the Jain sequence · 两层 Jain 序列的带电扇区

For every p ≥ 1 start with N = 2n particles at flux N<sub>φ,0</sub> = p(2n−1)+n−2. We can [recover the CF amplitudes](papers/02-charged.en.md#inversion) in the lowest quasihole and quasiparticle branches even when several flux quanta are added or removed, within the ranges in B02. Adding one quantum creates two quasiholes. For n ≥ 4, any [fixed positive local terms with flux-independent highest-weight tests](papers/02-charged.en.md#support) that individually annihilate every sufficiently large closed shell must retain extra zero modes beyond the entire two-level CF image.

对每个 p ≥ 1，从 N = 2n、N<sub>φ,0</sub> = p(2n−1)+n−2 的闭壳层出发。在 B02 给出的范围内，即使增减多个磁通量子，仍能从最低准空穴和准粒子分支的电子态[反推出 CF 振幅](papers/02-charged.md#inversion)。增加一个磁通量子产生两个准空穴。当 n ≥ 4 时，只要[最高权条件与磁通无关的局域正项](papers/02-charged.md#support)逐项湮灭所有充分大的闭壳层 Jain 态，在全部两层 CF 投影像之外就必然还有额外零模。

The counts use H of Paper I or its equal-kernel reduction. The test in A09 can leave extra states at higher flux. 这里采用第一篇的 H 或等核精简模型。加磁通后，A09 的检验可能留下额外零模。

**B03** and **B07** count the one- and two-hole kernels for the specified parent. **C01** gives a lower bound for the broader class of fixed positive local terms, for any fixed hole number. B03、B07 给出指定母模型的单、双空穴完整计数。C01 给出更一般的固定局域正项在任意固定空穴数的下界。[证书与复算 · Certificates](VERIFICATION.md#series)

| ID | English | 中文 |
|---|---|---|
| B01 · [Lean](lean/COVERAGE.md#b01) | [**Injectivity on two levels**](papers/02-charged.en.md#injection) · At fixed p ≥ 1, effective flux N<sub>φ</sub><sup>∗</sup> ≥ 0 and N ≥ N<sub>φ</sub><sup>∗</sup>+4, multiplication by Δᵖ followed by exact projection is injective on the full two-level CF space for either parity of N. | [**两层投影的单射性**](papers/02-charged.md#injection) · 固定 p ≥ 1。有效磁通 N<sub>φ</sub><sup>∗</sup> ≥ 0、N ≥ N<sub>φ</sub><sup>∗</sup>+4 时，两层 CF 态乘 Δᵖ 再完全投影的映射单射。奇偶粒子数均适用。 |
| B02 | [**Inverting the lowest CF branches**](papers/02-charged.en.md#inversion) · From N = 2n at closure the lowest branches have dimensions C(n+d+1,2d) for d added flux units with 1 ≤ d ≤ n+1 and C(n+3−d,2d) for d removed with n ≥ 3d, d ≥ 1. CF amplitudes can be recovered for every p. | [**最低 CF 分支的反演**](papers/02-charged.md#inversion) · 从 N = 2n 的闭壳加 d 个磁通，最低分支维数为 C(n+d+1,2d)，1 ≤ d ≤ n+1。减 d 个磁通时为 C(n+3−d,2d)，n ≥ 3d、d ≥ 1。对每个 p 均可恢复 CF 系数。 |
| B03 | [**Complete single-hole kernel**](papers/02-charged.en.md#singlehole) · For N = 2n+1, N<sub>φ</sub> = (2p+1)n−1 and n ≥ 4 the local kernel has 3n states. The upper-level hole, lower-level hole and hole dressed by a collective exciton contribute one angular momentum multiplet each, with n+2, n and n−2 states. | [**单准空穴的全部零模**](papers/02-charged.md#singlehole) · N = 2n+1、N<sub>φ</sub> = (2p+1)n−1、n ≥ 4 时，局域核恰有 3n 个态。上层空穴、下层空穴、带集体激子的空穴依次给 n+2、n、n−2 个态，各为一个角动量多重态。 |
| B04 | [**No single-quasiparticle zero mode**](papers/02-charged.en.md#singleparticle) · For N = 2n+1, N<sub>φ</sub> = (2p+1)n−2 and n ≥ 2 the local parent has trivial kernel. The lowest CF occupation (n−1,n+1,1) retains all n+3 states at L = (n+2)/2. This gives no energy ordering. | [**单准粒子扇区无零模**](papers/02-charged.md#singleparticle) · N = 2n+1、N<sub>φ</sub> = (2p+1)n−2、n ≥ 2 时局域母模型无零模。最低 CF 构型 (n−1,n+1,1) 投影后保留 L = (n+2)/2 的 n+3 个态。能谱排序待定。 |
| B05 | [**Two extra exciton branches**](papers/02-charged.en.md#excitons) · At N = 2n ≥ 8, N<sub>φ</sub> = p(2n−1)+n−1, coherent promotion from the second to the third CF level gives two extra zero-mode multiplets, L = n−2 and n−3, of total dimension 4n−8 modulo the full two-level image. | [**两条额外激子支**](papers/02-charged.md#excitons) · N = 2n ≥ 8、N<sub>φ</sub> = p(2n−1)+n−1 时，从第二层向第三层做相干提升，在完整两层 CF 像之外得到 L = n−2 和 n−3 两支零模，共 4n−8 个独立方向。 |
| B06 | [**Exact counts at small sizes**](papers/02-charged.en.md#smallshells) · For every p the N = 7 single hole has ten zero modes. Of the 60 states at N = 8 with two holes, the two-level occupations give 15+24+6 = 45, starting with 15 in the lowest branch. The remaining 15 form 2V₂ ⊕ V₁ ⊕ 2V₀. | [**小尺寸的逐自旋计数**](papers/02-charged.md#smallshells) · 对每个 p，N = 7 的单空穴有 10 个零模。N = 8 的双空穴有 60 个零模，其中两层构型给 15+24+6 = 45 个，最低分支占前 15 个。两层像外另有 2V₂ ⊕ V₁ ⊕ 2V₀。 |
| B07 | [**Complete two-hole count**](papers/02-charged.en.md#twoholes) · With one added flux at N = 2n, the kernel has 11, 28, 60, 100, 144, 189 states for n = 2,…,7. For n ≥ 8 the lowest branch, two-level image and local kernel have dimensions C(n+2,2), C(2n+2,2), (9n²−11n+8)/2. See (B.30), (B.33) for spin multiplicities. | [**双空穴的完整计数**](papers/02-charged.md#twoholes) · N = 2n 闭壳加一个磁通，n = 2,…,7 时零模数依次为 11、28、60、100、144、189。n ≥ 8 时最低分支、两层像、局域核的维数为 C(n+2,2)、C(2n+2,2)、(9n²−11n+8)/2。式 (B.30)、(B.33) 给出各自旋重数。 |
| C01 | [**Many-hole bound for positive terms**](papers/02-charged.en.md#support) · Use flux-independent linear conditions on highest weights. If each positive term kills all sufficiently large closed shells, two holes have at least (9n²−11n+8)/2 zero modes for n ≥ 4. At fixed hole number Nₕ the dimension ratio to the two-level image has limit inferior at least (3/2)<sup>Nₕ</sup>. See (B.44), (B.57). | [**局域正项的多空穴下界**](papers/02-charged.md#support) · 取与磁通无关的最高权线性条件。若相应正项逐项湮灭所有充分大的闭壳，则 n ≥ 4 时双空穴至少有 (9n²−11n+8)/2 个零模。固定空穴数 Nₕ，零模与两层投影像的维数比下极限至少为 (3/2)<sup>Nₕ</sup>。见 (B.44)、(B.57)。 |
| C02 | [**Degeneracy with signed terms**](papers/02-charged.en.md#locality) · Assume rotation invariance and fixed body and relative angular momentum cutoffs. Up to scalars, each local matrix entry in fixed highest-weight bases follows one algebraic branch in flux with no separate N dependence. If all large closed shells are eigenstates, at large n at least 3n one-hole and (9n²−11n+8)/2 two-hole states share the respective energies, which need not be minimal. | [**允许正负抵消时的简并**](papers/02-charged.md#locality) · 旋转不变，体数与相对角动量截断固定。除标量外，每个局域矩阵元在固定最高权基下沿同一磁通代数函数分支，不另依赖 N。若所有充分大的闭壳态都是本征态，则充分大时单、双空穴各至少有 3n、(9n²−11n+8)/2 个态同能。此能量未必最低。 |

### III · Static Schur complement · 静态 Schur 补

The variational kernel identity holds for any finite positive operator. For the stated pair contacts the CF identification requires N<sub>φ</sub>−p(N−1) ≥ 0. The long-range bounds hold at fixed p. Only p = 2 uses the original TK interaction and its quoted numerical constants.

消元的核恒等式适用于任意有限维正半定算符。对本文接触模型，两层 CF 解释要求 N<sub>φ</sub>−p(N−1) ≥ 0。长程下界对每个固定 p 成立，原 TK 模型的具体数值仅用于 p = 2。

| ID | English | 中文 |
|---|---|---|
| D01 | [**Static effective operator**](papers/03-schur.en.md#elimination) · Use pair contacts through relative degree p−1 in two degenerate physical Landau levels. Minimization at fixed LLL amplitude gives S = A − B D⁺ B†. At p = 2 we use TK normalization. | [**静态有效算符**](papers/03-schur.md#elimination) · 两条简并物理朗道能级上的两体接触项取相对总次数至 p−1 的全部系数。固定全 LLL 振幅做极小化，得到 S = A − B D⁺ B†。p = 2 取 TK 定标。 |
| D02 | [**Exact kernel after elimination**](papers/03-schur.en.md#kernel) · For N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−p(N−1) ≥ 0, ker S equals the full projected two-level CF space, of dimension C(2N<sub>φ</sub><sup>∗</sup>+4,N) if N ≥ N<sub>φ</sub><sup>∗</sup>+4. For n ≥ 2 there is a unique closed shell, both hole branches with (n+2)+n states and no single-quasiparticle zero mode. | [**消元后的精确零模**](papers/03-schur.md#kernel) · 有效磁通 N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−p(N−1) ≥ 0 时，ker S 是整个两层 CF 投影像。N ≥ N<sub>φ</sub><sup>∗</sup>+4 时维数为 C(2N<sub>φ</sub><sup>∗</sup>+4,N)。n ≥ 2 时闭壳唯一，单空穴保留两支共 (n+2)+n 个态，单准粒子无零模。 |
| D03 | [**Nonadditivity at infinite separation**](papers/03-schur.en.md#sphere) · At fixed particle number five, normalizing the planar pair pseudopotential V<sub>p−1</sub> to one, the mixed energy difference at opposite poles tends to δₚ > 0. At p = 2 it is 54130344250743 / 935358180945625. This is not a bulk gap. | [**无限远仍有能量差**](papers/03-schur.md#sphere) · 固定五个粒子，按平面极限下二体赝势 V<sub>p−1</sub> = 1 定标，球面两极的混合能量差趋于 δₚ > 0。p = 2 的精确值为 54130344250743 / 935358180945625。此极限不测量热力学能隙。 |
| D04 | [**Long-range four- and five-body widths**](papers/03-schur.en.md#plane) · The connected planar five-body spectral width has limit inferior at least δₚ > 0. For p ≥ 3 the four-body widths also have strictly positive limit inferior. At p = 2 the five-body width exceeds 0.05787 for every m ≥ 200. | [**四体和五体的长程谱宽**](papers/03-schur.md#plane) · 平面不可约五体块谱宽的下极限至少为 δₚ > 0。p ≥ 3 时不可约四体的谱宽下极限也严格为正。p = 2 的五体谱宽在所有 m ≥ 200 大于 0.05787。 |
| D05 | [**First persistent spectral width**](papers/03-schur.en.md#threshold) · The connected three-body term vanishes at m ≥ 3p+8. Four-body terms decay exponentially at p = 1, 2. The first persistent width after static elimination occurs at order five for p = 1, 2 and at order four for p ≥ 3. | [**首次不衰减的体数**](papers/03-schur.md#threshold) · 三体不可约项在 m ≥ 3p+8 恒为零。p = 1、2 时四体项指数衰减。故静态消元后谱宽不衰减的最低体数在 p = 1、2 时为五，p ≥ 3 时为四。 |
| D06 | [**Even and odd four-body limits**](papers/03-schur.en.md#widths) · For the contacts (D.2) at every p ≥ 3, finite pair matrices determine both limits. At fermionic 2/9 the four-body spectral width tends to 19684/39429 for even m and 5453/217646 for odd m. | [**四体谱宽的两个极限**](papers/03-schur.md#widths) · 对式 (D.2) 和每个 p ≥ 3，两个极限都由有限对矩阵给出。在费米 2/9，偶数 m 的四体谱宽趋于 19684/39429，奇数 m 时趋于 5453/217646。 |
| D07 | [**Finite thresholds for width bounds**](papers/03-schur.en.md#envelopes) · The bounds in (D.47) give computable sufficient thresholds for the widths to exceed half the respective cluster differences. They apply to five bodies for p ≥ 1 and four for p ≥ 3. At 2/9 these are m = 130 for four bodies and m = 253 for five. The thresholds need not be optimal. | [**谱宽正下界的有限起点**](papers/03-schur.md#envelopes) · 式 (D.47) 给出谱宽超过对应分簇能量差一半的充分阈值。五体适用于 p ≥ 1，四体适用于 p ≥ 3。2/9 时四体从 m = 130、五体从 m = 253 起成立。阈值未必最优。 |

### IV · Laughlin orbital entanglement spectrum · Laughlin 轨道纠缠谱

On a sphere at flux N<sub>φ</sub> = m(N−1), take the first ℓ<sub>A</sub> orbitals in A and the remaining ℓ<sub>B</sub> in B. Let a, b be their particle numbers and d the orbital sum in A minus ma(a−1)/2. Put r = ⌈m/2⌉, u = ℓ<sub>A</sub>−1−r(a−1), v = ℓ<sub>B</sub>−1−r(b−1). Write B(d,s,t) for the number of partitions of d in an s × t rectangle.

在磁通 N<sub>φ</sub> = m(N−1) 的球面上，A 占前 ℓ<sub>A</sub> 个轨道，B 占剩余 ℓ<sub>B</sub> 个轨道。记两侧人数为 a、b，d 为 A 的轨道指标和减去 ma(a−1)/2。令 r = ⌈m/2⌉，u = ℓ<sub>A</sub>−1−r(a−1)，v = ℓ<sub>B</sub>−1−r(b−1)。B(d,s,t) 表示 s × t 矩形内大小为 d 的分拆数。

> rank OEM(a,d) ≤ min { B(d,a,u), B(d,b,v) }

Equality holds at m = 2 and 3. The result counts orbital entanglement levels and gives no estimate of their spacings. 这里 m = 2、3 时逐块取等号，未估计能级间距。

| ID | English | 中文 |
|---|---|---|
| E01 | [**Finite orbital counting bound**](papers/04-laughlin-oes.en.md#bound) · For every integer m ≥ 1, one orbital cut of a spherical Laughlin state at ν = 1/m gives at most the smaller of the two partition counts in each particle-number and angular-momentum block. | [**有限轨道计数上界**](papers/04-laughlin-oes.md#bound) · 球面 Laughlin 态 ν = 1/m，m 为任意正整数。按轨道顺序切一刀，每个粒子数和角动量分块的非零奇异值个数至多为两侧分拆数的较小值。 |
| E02 | [**Exact counting at bosonic 1/2**](papers/04-laughlin-oes.en.md#bosons) · Every block attains the bound at every finite size and single orbital cut. Transposing the partitions on one side produces a positive definite Gram minor. | [**玻色 1/2 的等号**](papers/04-laughlin-oes.md#bosons) · 任意有限尺寸、任意单次轨道切割、全部分块都达到上界。转置一侧分拆后，得到正定 Gram 子矩阵。 |
| E03 | [**Exact counting at fermionic 1/3**](papers/04-laughlin-oes.en.md#fermions) · Every block attains the bound for any finite size and single orbital cut. For transposed rectangles a quotient-ring recursion forces total rank C(a+b,a), saturating every block separately. | [**费米 1/3 的等号**](papers/04-laughlin-oes.md#fermions) · 任意有限尺寸的每个单次轨道切割都逐块达到上界。两矩形互为转置时，商环递推给出总秩 C(a+b,a)，结合逐块上界即得结论。 |

### V · Many quasiholes and particle cuts · 多空穴与粒子切割

On the sphere take integer p ≥ 1 and put μ = N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−p(N−1). The hole number h = 2μ+4−N and s = (N−h−4)/2 are nonnegative integers. The lowest branch puts all h holes in Λ₁. C(a,b) denotes a binomial coefficient.

球面上取正整数 p，μ = N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−p(N−1)。h = 2μ+4−N 为空穴数，s = (N−h−4)/2，均取非负整数。最低分支把 h 个洞全放在 Λ₁。C(a,b) 表示二项式系数。

[Proof inputs and checks · 证明依据与复算](VERIFICATION.md#holes) · [II · Two holes](papers/02-charged.en.md#twoholes) · [第二篇 · 双空穴](papers/02-charged.md#twoholes)

| ID | English | 中文 |
|---|---|---|
| F03 | [**Exact counting at any fixed number of holes**](papers/05-holes.en.md#manyholes) · On the sphere set N = 2s+h+4, N<sub>φ</sub><sup>∗</sup> = s+h for h holes. For s ≥ S(h) the lowest branch, two-level image and local kernel have dimensions C(s+h+3,h), C(N+h,h) and ∑<sub>r=0</sub><sup>h</sup> C(s+r−1,r) C(N+h−2r,h−r). The first factor is 1 at r = 0. Their ratio tends to 1 ∶ 2<sup>h</sup> ∶ 3<sup>h</sup> at fixed h. The proof gives spin multiplicities and a sufficient S(h). | [**固定任意空穴数的完整计数**](papers/05-holes.md#manyholes) · 球面上 N = 2s+h+4，N<sub>φ</sub><sup>∗</sup> = s+h，h 为空穴数。s ≥ S(h) 时，最低分支、两层像、局域核的维数为 C(s+h+3,h)、C(N+h,h)、∑<sub>r=0</sub><sup>h</sup> C(s+r−1,r) C(N+h−2r,h−r)。r = 0 时第一因子取 1。固定 h，三者之比趋于 1 ∶ 2<sup>h</sup> ∶ 3<sup>h</sup>。正文给出角动量分解和充分阈值 S(h)。 |
| F04 | [**Body order required to select the lowest branch**](papers/05-holes.en.md#particlesupport) · With s,h ≥ 1 as in F03, the lowest branch and the full two-level image have the same k-particle support for k ≤ ⌊s/(p+1)⌋. For s ≥ S(h) the entire local kernel shares this support. A sum of positive terms selecting either CF space as its kernel needs body order at least 1+⌊s/(p+1)⌋, even with size-dependent coefficients and arbitrary orbital range. | [**选出最低分支所需的体数**](papers/05-holes.md#particlesupport) · 取 F03 的 s,h ≥ 1。k ≤ ⌊s/(p+1)⌋ 时，最低分支与两层像的 k 粒子支撑相同。s ≥ S(h) 时整个局域核也有相同支撑。要用半正定项之和恰好选出最低分支或两层像，最高体数至少为 1+⌊s/(p+1)⌋。允许系数随尺寸变化，轨道范围任意。 |

### VI · Torus zero modes and local pinning · 环面零模与局域钉扎

On a flat torus take even p ≥ 2, D = 2p+1 and N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−pN. Fix the electronic boundary twists. Each Λ level has N<sub>φ</sub><sup>∗</sup> orbitals. C(a,b) denotes a binomial coefficient.

平直环面上 p ≥ 2 为偶数，D = 2p+1，N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−pN。固定电子边界扭转，两个 Λ 能级各有 N<sub>φ</sub><sup>∗</sup> 个轨道。C(a,b) 表示二项式系数。

[Boundary conditions and checks · 边界条件与复算](VERIFICATION.md#torus) · [I · Sphere](papers/01-jain.en.md#parent) · [第一篇 · 球面](papers/01-jain.md#parent)

| ID | English | 中文 |
|---|---|---|
| G01 | [**Densest zero modes on a torus**](papers/06-torus.en.md#torus) · For even p ≥ 2 let D = 2p+1 and N = 2n ≥ 6. On every flat torus with arbitrary electronic boundary twists, the magnetic translates of a fully projected Jain state span the D-dimensional local kernel at N<sub>φ</sub> = Dn. There are no zero modes below this flux. | [**环面上的最密零模**](papers/06-torus.md#torus) · 偶数 p ≥ 2，D = 2p+1，N = 2n ≥ 6。对任意平直环面和电子边界扭转，N<sub>φ</sub> = Dn 时完全投影 Jain 态的磁平移张成局域核，维数恰为 D。更低磁通无零模。 |
| G04 | [**Local pins for upper-level holes**](papers/06-torus.en.md#pinning) · With p,D as in G01 take N = 2b+h, m = b+h, N<sub>φ</sub> = pN+m and b ≥ 3. Two- and three-body pins at h prescribed upper-level holes, with multiplicities for collisions, leave exactly D zero modes. Their span over all positions has dimension (N<sub>φ</sub>/m) C(m,h). This count leaves the full unpinned kernel open for h > 0. | [**上层空穴的局域钉扎**](papers/06-torus.md#pinning) · 取 G01 的 p、D，N = 2b+h，m = b+h，N<sub>φ</sub> = pN+m，b ≥ 3。指定 h 个上层空穴的位置，允许重合并按重数施加条件。加上二、三体钉扎后核维数恰为 D。所有位置的解张成 (N<sub>φ</sub>/m) C(m,h) 维空间。撤去钉扎后的整个核未由此确定。 |
