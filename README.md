# FQHE Research · 分数量子霍尔研究

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

## Overview

[Jain parent Hamiltonians](papers/01-jain.en.md) · [Charged sectors](papers/02-charged.en.md) · [Static elimination](papers/03-schur.en.md) · [Laughlin orbital entanglement](papers/04-laughlin-oes.en.md) · [Lean 4 · Build and audit · 编译与核验](lean/README.md)

We construct an [**exact local parent Hamiltonian**](papers/01-jain.en.md#parent) for every **fully projected Jain state** in the **two-level sequence ν = 2/(2p+1)** at nonnegative effective flux and integer p ≥ 1. The Hamiltonian acts entirely in the lowest Landau level (LLL). In the composite fermion (CF) description of the fractional quantum Hall effect, two Λ levels are filled and p is the exponent of the Jastrow factor. Even p gives fermions (2/5, 2/9, 2/13, …) and odd p gives bosons (2/3, 2/7, 2/11, …).

**[Lean 4](lean/COVERAGE.md)** · This repository includes complete Lean proofs for **3 of 21 results**. 本仓库列出的 **21 项成果**中，以下 **3 项**已公开完整的 Lean 证明。

| ID | Result | 结论 | Range · 适用范围 (n, p ∈ ℤ) |
|---|---|---|---|
| [A01](lean/COVERAGE.md#a01) | Unique densest zero mode | 唯一最密零模 | N = 2n ≥ 4, p ≥ 1 |
| [A02](lean/COVERAGE.md#a02) | Full clustering kernel | 聚类约束的完整核 | N = 2n ≥ 4, p ≥ 1 |
| [A03](lean/COVERAGE.md#a03) | Rank of the six-body constraint | 六体条件的秩 | N = 2n ≥ 6, p ≥ 1 |

**[Unique densest zero mode](papers/01-jain.en.md#parent)** · On the sphere, for every closed shell N = 2n ≥ 4, the projected state is the only zero mode at flux F = p(N−1)+n−2. There are no zero modes at lower flux. The [two- through five-body clustering conditions](papers/01-jain.en.md#clustering) alone leave ⌊(N+2)/4⌋ singlets at F. For N ≥ 6, excluding [one six-body multiplet](papers/01-jain.en.md#functional) at relative angular momentum **m = 15p+3** selects the Jain state. For the fermionic Jain 2/5 state this gives m = 33. Whether this model has a positive thermodynamic gap is unknown.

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

**[2/5 态的高朗道能级消元](papers/03-schur.md#kernel)**　对两条电子朗道能级上的 Trugman–Kivelson 相互作用取静态 Schur 补，闭壳层仍得到同一个 Jain 态，上述单准空穴扇区恰有 **2n+2 个零模**。消元产生了长程相互作用。即使相对角动量任意大，[不可约五体赝势](papers/03-schur.md#plane)的谱宽仍有正的下界。

## Papers · 研究稿

**Four papers in English and Chinese** · [Reading guide](pdf/overview-en.pdf) · [Collected papers](pdf/FQHE-en.pdf) · [References](CITATIONS.md) · [Checks](VERIFICATION.md)

**四篇中英文研究稿** · [四页导读](pdf/overview-zh.pdf) · [中文合订本](pdf/FQHE-zh.pdf) · [文献与范围](CITATIONS.md) · [复算与编译](VERIFICATION.md)

| Paper | English PDF | 中文 PDF | Online · 在线阅读 | LaTeX |
|---|---|---|---|---|
| I | [Exact six-body parent Hamiltonians for the two-level Jain sequence](pdf/01-jain.en.pdf) | [两层 Jain 序列的精确六体母哈密顿量](pdf/01-jain.pdf) | [English](papers/01-jain.en.md) · [中文](papers/01-jain.md) | [EN](papers/01-jain/en.tex) · [中文](papers/01-jain/zh.tex) |
| II | [Charged excitations and local constraints for the fully projected Jain state](pdf/02-charged.en.pdf) | [完全投影 Jain 态的带电激发与局域约束](pdf/02-charged.pdf) | [English](papers/02-charged.en.md) · [中文](papers/02-charged.md) | [EN](papers/02-charged/en.tex) · [中文](papers/02-charged/zh.tex) |
| III | [Landau-level elimination and the long-range tail of the five-body pseudopotential](pdf/03-schur.en.pdf) | [高朗道能级消元与五体赝势的长程尾部](pdf/03-schur.pdf) | [English](papers/03-schur.en.md) · [中文](papers/03-schur.md) | [EN](papers/03-schur/en.tex) · [中文](papers/03-schur/zh.tex) |
| IV | [Orbital entanglement counting for Laughlin states on finite spheres](pdf/04-laughlin-oes.en.pdf) | [有限球面 Laughlin 态的轨道纠缠谱计数](pdf/04-laughlin-oes.pdf) | [English](papers/04-laughlin-oes.en.md) · [中文](papers/04-laughlin-oes.md) | [EN](papers/04-laughlin-oes/en.tex) · [中文](papers/04-laughlin-oes/zh.tex) |

[Human and AI contributions · 贡献说明](AI_CONTRIBUTIONS.md) — ChatGPT contributed to the derivations and writing. These working papers are open for review. 本辑为供复核的研究稿，ChatGPT 参与了推导与写作。

## Results

Each result links to the proof in both languages. C(a,b) denotes a binomial coefficient. The first four pages of each collected PDF form a clickable index. 下面每项均可跳至中英文推导。C(a,b) 表示二项式系数。合订本前四页可点击跳转。

### I · Two-level Jain sequence · 两层 Jain 序列

**[Interaction · 相互作用](papers/01-jain.md#functional)**　[English](papers/01-jain.en.md#functional)

For k = 2, 3, 4, 5 exclude m below (p−1, 3p−1, 6p, 10p+1), respectively. At k = 6 impose the following condition at m = 15p+3 with Eq. (16) defining the coefficients. 二至五体排斥上述阈值以下的所有通道。六体只在 m = 15p+3 施加下式，系数定义见式 (16)。

> (3p+1)² a₁₁ + (9p³+43p²+19p+1) a₀₁ − 4(p−1)²(2p+1) a₀₀ = 0

| ID | English | 中文 |
|---|---|---|
| A01 · [Lean](lean/COVERAGE.md#a01) | [**Unique densest zero mode**](papers/01-jain.en.md#parent) · On the sphere with N = 2n ≥ 4 and integer p ≥ 1, the fully projected two-level Jain state is the unique zero mode at flux F = p(N−1)+n−2. No zero mode exists below F. Even p gives fermions and odd p gives bosons. | [**唯一最密零模**](papers/01-jain.md#parent) · 球面上 N = 2n ≥ 4，p 为正整数。磁通 F = p(N−1)+n−2 时，完全投影的两层 Jain 态是唯一零模。更低磁通无零模。偶 p 为费米子，奇 p 为玻色子。 |
| A02 · [Lean](lean/COVERAGE.md#a02) | [**Full clustering kernel**](papers/01-jain.en.md#clustering) · At the target flux, the two- through five-body constraints leave exactly floor((N+2)/4) singlets. The projected states at integer q ≥ 1, rescaled by Δ to the power p−q, span this kernel. All higher clustering bounds of the same sequence leave it unchanged. | [**聚类约束的完整核**](papers/01-jain.md#clustering) · 在目标磁通，二至五体约束恰好留下 floor((N+2)/4) 个旋转单态。它们由各正整数 q 的投影态乘以 Δ 的 p−q 次幂张成。加入同一系列的全部重合阶下界也不会缩小这个空间。 |
| A03 · [Lean](lean/COVERAGE.md#a03) | [**Rank of the six-body constraint**](papers/01-jain.en.md#geometry) · Let d = floor((N+2)/4). For N ≥ 6 the dual consists of polynomials of degree at most d satisfying 2f′(0)+nf(0) = 0. Six-body measurements span precisely the subspace with f(3+1/p) = 0 and hence have rank d−1. | [**六体条件的秩**](papers/01-jain.md#geometry) · 取 d = floor((N+2)/4)。当 N ≥ 6 时，候选空间的对偶由次数至多 d、满足 2f′(0)+nf(0) = 0 的多项式表示。六体测量恰好张满 f(3+1/p) = 0 的子空间，秩为 d−1。 |
| A04 | [**Selected amplitudes**](papers/01-jain.en.md#transfer) · For p = 2 and n ≥ 3, products of two fixed 2 × 2 matrices give every root-normalized amplitude indexed by an R,S word in Eq. (7). This representation covers a specified family of paired exponents. | [**指定构型的振幅**](papers/01-jain.md#transfer) · p = 2、n ≥ 3 时，式 (7) 的每个 R、S 串的归一化系数都由两个固定的 2 × 2 矩阵相乘给出。该表示只覆盖指定的成对指数构型。 |
| A05 | [**Six-body minimality at fixed cutoff**](papers/01-jain.en.md#minimality) · Fix an integer p ≥ 1 and a relative angular momentum cutoff T. On every sufficiently large closed shell, any rotationally invariant interaction of order at most five having the projected Jain state as an eigenstate gives the same energy to all ⌊(N+2)/4⌋ singlets of A02. The coefficients may have either sign and vary independently with size. With a common cutoff, six bodies suffice at T ≥ 15p+3. Below that value no body order suffices. | [**固定截断下六体最小性**](papers/01-jain.md#minimality) · 固定正整数 p 和相对角动量上限 T。对每个充分大的闭壳层，若旋转不变、最高五体的相互作用以投影 Jain 态为本征态，同能空间必包含 A02 的全部 ⌊(N+2)/4⌋ 个单态。允许正负抵消和逐尺寸选取系数。各体数共同截断时，T ≥ 15p+3 才能用六体选出目标，低于该值时任何体数都不够。 |
| A06 | [**Four multiplets with the same kernel**](papers/01-jain.en.md#reduction) · At any flux, retain the pair exclusions and one multiplet per order from three through six at 3p−3, 6p−2, 10p and 15p+3. Positive couplings give the original kernel. For p = 1, 2 the pair term is absent and four is minimal for a fixed list of positive multiplet projectors selecting the unique zero mode from N = 4 onward. | [**四个多重态与等核精简**](papers/01-jain.md#reduction) · 任意磁通，保留原二体项，在三至六体相对角动量 3p−3、6p−2、10p、15p+3 处各罚一个多重态，正耦合下与完整模型等核。p = 1、2 时二体项为空，要求从 N = 4 起每个闭壳均为唯一零模的固定正投影清单至少需要四项。 |
| A07 | [**Explicit local contact operators**](papers/01-jain.en.md#contact) · At 2/5, integrated contact terms of derivative orders 3, 10, 20 and 33 reproduce the reduced multiplet projectors throughout the LLL. Explicit operators and norms are given for every p. The full and reduced spectra can differ. | [**显式局域接触算符**](papers/01-jain.md#contact) · 在 2/5，3、10、20、33 阶重合导数的球面积分逐项等于精简模型的多重态投影，等式在整个 LLL 成立。给出一般 p 的算符与归一化。完整低通道模型与精简模型可以不同谱。 |

### II · Charged sectors at 2/5 · 2/5 态的带电扇区

Start with N = 2n electrons at flux F₀ = 5n−4. We can [recover the CF amplitudes](papers/02-charged.en.md#inversion) in the lowest quasihole and quasiparticle branches even when several flux quanta are added or removed, within the ranges in B02. Adding one quantum creates two quasiholes. For n ≥ 4, any [fixed positive local terms](papers/02-charged.en.md#support) that individually annihilate every sufficiently large closed shell must retain extra zero modes beyond the entire two-level CF image.

从 N = 2n 个电子、磁通 F₀ = 5n−4 的闭壳层出发。在 B02 给出的范围内，即使增减多个磁通量子，仍能从最低准空穴和准粒子分支的电子态[反推出 CF 振幅](papers/02-charged.md#inversion)。增加一个磁通量子产生两个准空穴。当 n ≥ 4 时，只要[固定的局域正项](papers/02-charged.md#support)逐项湮灭所有充分大的闭壳层 Jain 态，在全部两层 CF 投影像之外就必然还有额外零模。

**B03** counts the single-hole zero modes of the six-body model exactly. **C01** gives a two-hole lower bound for the broader class of local interactions. B03 精确计数六体模型的单准空穴零模，C01 给出更一般的局域相互作用下双准空穴零模数的下界。

| ID | English | 中文 |
|---|---|---|
| B01 | [**Injectivity on two levels**](papers/02-charged.en.md#injection) · For effective flux m ≥ 0 and N ≥ m+4, multiplication by the squared Jastrow factor followed by exact projection is injective on the full two-level CF space, for even or odd N. | [**两层投影的单射性**](papers/02-charged.md#injection) · 有效磁通 m ≥ 0，电子数 N ≥ m+4 时，任意两层 CF 态乘两重 Jastrow 因子再完全投影，所有线性独立关系都保留。奇偶粒子数均适用。 |
| B02 | [**Inverting the lowest CF branches**](papers/02-charged.en.md#inversion) · Starting with 2n electrons, the lowest branch has dimension C(n+d+1,2d) for d added flux quanta with 1 ≤ d ≤ n+1, and C(n+3−d,2d) for d removed with n ≥ 3d and d ≥ 1. The electronic state determines all CF amplitudes in either branch. | [**最低 CF 分支的反演**](papers/02-charged.md#inversion) · 从 2n 个电子的闭壳加 d 个磁通，最低分支维数为 C(n+d+1,2d)，1 ≤ d ≤ n+1。减 d 个磁通时为 C(n+3−d,2d)，n ≥ 3d、d ≥ 1。两侧均能从电子态恢复 CF 系数。 |
| B03 | [**Complete single-hole kernel**](papers/02-charged.en.md#singlehole) · For N = 2n+1, F = 5n−1 and n ≥ 4 the six-body model has exactly 3n zero modes. A hole in the upper level, a hole in the lower level and a hole with a collective exciton give one multiplet each at L = (n+1)/2, (n−1)/2 and (n−3)/2, respectively. | [**单空穴的全部零模**](papers/02-charged.md#singlehole) · 六体模型在 N = 2n+1、F = 5n−1、n ≥ 4 时恰有 3n 个零模。L = (n+1)/2、(n−1)/2、(n−3)/2 各一套，分别来自上层洞、下层洞和带集体激子的空穴。 |
| B04 | [**No single-quasiparticle zero mode**](papers/02-charged.en.md#singleparticle) · At N = 2n+1, F = 5n−2 and n ≥ 4 the six-body kernel is trivial. Projection preserves all n+3 states of the lowest CF configuration (n−1,n+1,1) at L = (n+2)/2. Their energy ordering remains undetermined. | [**单粒子扇区无零模**](papers/02-charged.md#singleparticle) · N = 2n+1、F = 5n−2、n ≥ 4 时，六体模型的核为零。最低 CF 构型 (n−1,n+1,1) 投影后保留 L = (n+2)/2 的 n+3 个态。此结论不确定它们的能谱排序。 |
| B05 | [**Two extra exciton branches**](papers/02-charged.en.md#excitons) · At N = 2n ≥ 8 and F = 5n−3 a coherent promotion from the second to the third CF level produces zero modes at L = n−2 and n−3. They supply 4n−8 independent directions modulo the full two-level image. | [**两条额外激子支**](papers/02-charged.md#excitons) · N = 2n ≥ 8、F = 5n−3 时，将第二层的一个 CF 相干地提升到第三层，可在全部两层投影像之外构造 L = n−2 和 n−3 两套零模，共 4n−8 个独立方向。 |
| C01 | [**Two-hole lower bound**](papers/02-charged.en.md#support) · If fixed positive local terms individually annihilate every sufficiently large closed shell, adding one flux at N = 2n ≥ 8 gives at least C(2n+2,2)+4n−8 zero modes. The lowest CF branch contains only C(n+2,2) states. | [**双空穴零模下界**](papers/02-charged.md#support) · 若固定局域正项逐项湮灭所有充分大的闭壳态，则 N = 2n ≥ 8 加一磁通后，零模数至少为 C(2n+2,2)+4n−8。最低 CF 分支只有 C(n+2,2) 个态。 |
| C02 | [**Degeneracy with signed terms**](papers/02-charged.en.md#locality) · With fixed body and angular momentum cutoffs and one algebraic branch across fluxes, the closed-shell eigenstate condition for all large n forces degeneracies of at least 3n for one hole and C(2n+2,2)+4n−8 for two holes at large n. The common energy need not be minimal. | [**允许正负抵消时的简并**](papers/02-charged.md#locality) · 固定体数和相对角动量上限，跨磁通使用同一代数分支。若所有充分大的闭壳态都是本征态，则充分大时单空穴至少有 3n 个态同能，双空穴至少有 C(2n+2,2)+4n−8 个态同能。该能量未必最低。 |

### III · Static Schur complement · 静态 Schur 补

The kernel identity in D02 holds for every finite-dimensional positive semidefinite Hamiltonian. The physical two-level CF identification assumes F−2(N−1) ≥ 0. The counts at 2/5 and the long-range effects in D03–D04 concern the specific two-level Trugman–Kivelson interaction.

D02 的零模恒等式适用于任意有限维正半定哈密顿量。解释为两个物理 CF 能级时取 F−2(N−1) ≥ 0。2/5 态的零模计数和 D03、D04 的长程效应则来自对两条简并朗道能级上指定的 Trugman–Kivelson 相互作用做静态消元。

| ID | English | 中文 |
|---|---|---|
| D01 | [**Static effective operator**](papers/03-schur.en.md#elimination) · For the two-level Trugman–Kivelson interaction, minimizing over higher-level components at fixed lowest-level amplitude gives S = A − B D⁺ B†, with D⁺ the Moore–Penrose inverse. The full norm is unconstrained. | [**静态有效算符**](papers/03-schur.md#elimination) · 对两条简并电子朗道能级的 TK 相互作用，固定最低层分量并对其余分量极小化，得到 S = A − B D⁺ B†。这里 D⁺ 是广义逆。该极小化没有固定全态的范数。 |
| D02 | [**Exact kernel after elimination**](papers/03-schur.en.md#kernel) · For finite positive semidefinite H, ker S = P(ker H). For n ≥ 2 the two-level TK model retains a unique projected Jain state at closure and both ordinary hole multiplets (2n+2 states) at N = 2n+1, F = 5n−1. | [**消元后的精确零模**](papers/03-schur.md#kernel) · 有限维正半定 H 满足 ker S = P(ker H)。在两层 TK 模型中，n ≥ 2 的闭壳只剩一个投影 Jain 态。单空穴 N = 2n+1、F = 5n−1、n ≥ 2 时保留两个普通洞多重态，共 2n+2 个态。 |
| D03 | [**Nonadditivity at infinite separation**](papers/03-schur.en.md#sphere) · In planar units V₁ = 1, for five electrons in two clusters at opposite poles, the mixed energy difference tends to 54130344250743 / 935358180945625, about 0.05787125, at infinite separation. This fixed-particle limit does not measure a thermodynamic gap. | [**无限远仍有能量差**](papers/03-schur.md#sphere) · 取平面极限 V₁ = 1 为单位。固定五个电子，球面南北两簇相距趋于无穷时，混合能量差趋于 54130344250743 / 935358180945625，约为 0.05787125。这里固定粒子数，不能据此读出热力学能隙。 |
| D04 | [**Persistent five-body spectral width**](papers/03-schur.en.md#plane) · With planar V₁ = 1, subtracting all lower-body contributions leaves spectral width greater than 0.05787 in every connected five-body block at relative angular momentum m ≥ 200. Even separate scalar shifts in each block cannot restore exponential decay. | [**五体谱宽不衰减**](papers/03-schur.md#plane) · 平面取 V₁ = 1，扣除全部低体贡献后，每个相对角动量 m ≥ 200 的不可约五体块谱宽均大于 0.05787。即使逐块平移能量，也无法得到指数衰减的尾部。 |

### IV · Laughlin orbital entanglement spectrum · Laughlin 轨道纠缠谱

On a sphere at flux F = m(N−1), take the first ℓₐ orbitals in A and the remaining ℓᵦ in B. Let a, b be their particle numbers and d the orbital sum in A minus ma(a−1)/2. Put r = ⌈m/2⌉, u = ℓₐ−1−r(a−1), v = ℓᵦ−1−r(b−1). Write B(d,s,t) for the number of partitions of d in an s × t rectangle.

在磁通 F = m(N−1) 的球面上，A 占前 ℓₐ 个轨道，B 占剩余 ℓᵦ 个轨道。记两侧人数为 a、b，d 为 A 的轨道指标和减去 ma(a−1)/2。令 r = ⌈m/2⌉，u = ℓₐ−1−r(a−1)，v = ℓᵦ−1−r(b−1)。B(d,s,t) 表示 s × t 矩形内大小为 d 的分拆数。

> rank OEM(a,d) ≤ min { B(d,a,u), B(d,b,v) }

Equality holds at m = 2 and 3. The result counts orbital entanglement levels and gives no estimate of their spacings. 这里 m = 2、3 时逐块取等号，未估计能级间距。

| ID | English | 中文 |
|---|---|---|
| E01 | [**Finite orbital counting bound**](papers/04-laughlin-oes.en.md#bound) · For every integer m ≥ 1, one orbital cut of a spherical Laughlin state at ν = 1/m gives at most the smaller of the two partition counts in each particle-number and angular-momentum block. | [**有限轨道计数上界**](papers/04-laughlin-oes.md#bound) · 球面 Laughlin 态 ν = 1/m，m 为任意正整数。按轨道顺序切一刀，每个粒子数和角动量分块的非零奇异值个数至多为两侧分拆数的较小值。 |
| E02 | [**Exact counting at bosonic 1/2**](papers/04-laughlin-oes.en.md#bosons) · Every block attains the bound at every finite size and single orbital cut. Transposing the partitions on one side produces a positive definite Gram minor. | [**玻色 1/2 的等号**](papers/04-laughlin-oes.md#bosons) · 任意有限尺寸、任意单次轨道切割、全部分块都达到上界。转置一侧分拆后，得到正定 Gram 子矩阵。 |
| E03 | [**Exact counting at fermionic 1/3**](papers/04-laughlin-oes.en.md#fermions) · Every block attains the bound for any finite size and single orbital cut. For transposed rectangles a quotient-ring recursion forces total rank C(a+b,a), saturating every block separately. | [**费米 1/3 的等号**](papers/04-laughlin-oes.md#fermions) · 任意有限尺寸的每个单次轨道切割都逐块达到上界。两矩形互为转置时，商环递推给出总秩 C(a+b,a)，结合逐块上界即得结论。 |
