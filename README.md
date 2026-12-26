# FQHE Research · 分数量子霍尔研究

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

## Overview

[Jain parent Hamiltonians](papers/01-jain.en.md) · [Charged sectors](papers/02-charged.en.md) · [Static elimination](papers/03-schur.en.md) · [Laughlin orbital entanglement](papers/04-laughlin-oes.en.md) · [Lean 4 · Build and audit · 编译与核验](lean/README.md)

We construct an [**exact local parent Hamiltonian**](papers/01-jain.en.md#parent) for every **fully projected Jain state** in the **two-level sequence ν = 2/(2p+1)** at nonnegative effective flux and integer p ≥ 1. The Hamiltonian acts entirely in the lowest Landau level (LLL). In the composite fermion (CF) description of the fractional quantum Hall effect, two Λ levels are filled and p is the exponent of the Jastrow factor. Even p gives fermions (2/5, 2/9, 2/13, …) and odd p gives bosons (2/3, 2/7, 2/11, …).

**[Lean 4](lean/COVERAGE.md)** · This repository includes complete Lean proofs for **3 of 28 results**. 本仓库列出的 **28 项成果**中，以下 **3 项**已公开完整的 Lean 证明。

| ID | Result | 结论 | Range · 适用范围 (n, p ∈ ℤ) |
|---|---|---|---|
| [A01](lean/COVERAGE.md#a01) | Unique densest zero mode | 唯一最密零模 | N = 2n ≥ 4, p ≥ 1 |
| [A02](lean/COVERAGE.md#a02) | Full clustering kernel | 聚类约束的完整核 | N = 2n ≥ 4, p ≥ 1 |
| [A03](lean/COVERAGE.md#a03) | Rank of the six-body constraint | 六体条件的秩 | N = 2n ≥ 6, p ≥ 1 |

**[Unique densest zero mode](papers/01-jain.en.md#parent)** · On the sphere, for every closed shell N = 2n ≥ 4, the projected state is the only zero mode at flux N<sub>φ</sub> = p(N−1)+n−2. There are no zero modes at lower flux. The [two- through five-body clustering conditions](papers/01-jain.en.md#clustering) alone leave ⌊(N+2)/4⌋ singlets at N<sub>φ</sub>. For N ≥ 6, excluding [one six-body multiplet](papers/01-jain.en.md#functional) at relative angular momentum **m = 15p+3** selects the Jain state. For the fermionic Jain 2/5 state this gives m = 33. Whether this model has a positive thermodynamic gap is unknown.

**[Singlets squeezed from the Jain root](papers/01-jain.en.md#squeezing)** · At closure the squeezed singlets coincide with the full clustering kernel. This proves the fermionic 2/5 [count conjectured by Regnault, Bernevig and Haldane](https://arxiv.org/pdf/0901.2121#page=4). Sections 22–24 give an independent count and a basis of symmetrized graph polynomials. [Exact checks](VERIFICATION.md#a08)

**[Reduced projectors and contact operators](papers/01-jain.en.md#reduction)** · Keep the pair exclusions below p−1 and one multiplet each at 3p−3, 6p−2, 10p and 15p+3 for three through six particles. The [contact integrals](papers/01-jain.en.md#contact) equal these projectors throughout the LLL. For N<sub>φ</sub> ≥ 5p+1, matching all kernels from two through six particles at the same flux requires exactly ⌊(p−1)/2⌋+4 positive multiplets. [All-p tables](checks/series_contact.py) · [2/5 tables](checks/contact_tables/)

**[One rotationally averaged test](papers/01-jain.en.md#rotation)** · At closure a single six-body test suffices for n ≥ 3. It can exclude many multiplets. At 2/5 with N = 12 it excludes **197** of them, while the reduced list uses **four** across orders three to six. After adding h ≥ 0 flux units the kernels still agree if n ≥ 4+5h. For six fermions at N<sub>φ</sub> = 12 the test leaves 36 states and the local parent leaves 28. [Exact comparison](VERIFICATION.md#rotation)

**[Six bodies are necessary at fixed cutoff](papers/01-jain.en.md#minimality)** · Fix p and any finite relative angular momentum cutoff T. On every sufficiently large closed shell, a rotationally invariant interaction involving at most five particles that retains the projected Jain state as an eigenstate must give **all ⌊(N+2)/4⌋ singlets** the same energy. This holds even with cancellations across body orders and coefficients chosen independently at each size. With a common cutoff T ≥ 15p+3, the minimum body order is six. For T < 15p+3, even higher-body terms cannot isolate the target. [Arithmetic checks](VERIFICATION.md#a05)

**[Single quasihole throughout the sequence](papers/02-charged.en.md#singlehole)** · For N = 2n+1 at flux (2p+1)n−1, n ≥ 4, the local parent has **3n zero modes**. The ordinary CF hole multiplets account for 2n+2 states. A hole with a collective exciton contributes n−2 more. At [one unit less flux](papers/02-charged.en.md#singleparticle) the kernel is trivial for every n ≥ 2, even though all n+3 states of the lowest CF configuration survive projection.

**[Complete two-hole count](papers/02-charged.en.md#twoholes)** · At N = 2n with one extra flux, the same local parent has **(9n²−11n+8)/2 zero modes for n ≥ 8**. For n = 2 through 7 the exact counts are 11, 28, 60, 100, 144 and 189. The ordinary two-level image has 11 states at n = 2 and C(2n+2,2) for n ≥ 3. [Exact checks](VERIFICATION.md#series)

**[Static elimination](papers/03-schur.en.md#kernel)** · With the two-level contact in (D.1) the Schur complement retains exactly **2n+2 single-hole zero modes** for every p and n ≥ 2. The [first nondecaying spectral width](papers/03-schur.en.md#threshold) occurs at five bodies for p = 1, 2 and four for p ≥ 3. At 2/9 its [even and odd limits](papers/03-schur.en.md#widths) differ. [Checks and scope](VERIFICATION.md#series)

**[Finite-size Laughlin orbital entanglement spectrum](papers/04-laughlin-oes.en.md#bound)** · For a single orbital cut on the sphere we prove the partition-count upper bound for every ν = 1/m. **Every block saturates it at [bosonic 1/2](papers/04-laughlin-oes.en.md#bosons) and [fermionic 1/3](papers/04-laughlin-oes.en.md#fermions)**, at any finite particle number and cut. The count concerns nonzero eigenvalues with multiplicities.

## 研究概述

我们在最低朗道能级（LLL）内，为非负有效磁通下的**整个两层 Jain 序列 ν = 2/(2p+1)** 构造了[**完全投影态的精确局域母哈密顿量**](papers/01-jain.md#parent)。在分数量子霍尔效应的复合费米子（CF）图像中，这一序列填满两条 Λ 能级，Jastrow 因子的幂次 p 取任意正整数。偶数 p 对应费米子（2/5、2/9、2/13 等），奇数 p 对应玻色子（2/3、2/7、2/11 等）。

**[唯一最密零模](papers/01-jain.md#parent)**　球面上任意闭壳层 N = 2n ≥ 4，在磁通 N<sub>φ</sub> = p(N−1)+n−2 时只有一个零模，即完全投影的 Jain 态。更低磁通下没有零模。在目标磁通下，[二至五体重合阶约束](papers/01-jain.md#clustering)仍留下 ⌊(N+2)/4⌋ 个旋转单态。当 N ≥ 6 时，在相对角动量 **m = 15p+3** 处再排斥[一个六体多重态](papers/01-jain.md#functional)，就能唯一选出 Jain 态。费米子 2/5 态对应 m = 33。热力学极限下是否存在正的体能隙仍待证明。

**[受挤压单态计数](papers/01-jain.md#squeezing)**　闭壳层上，Jain 根构型支配的单态空间与二至五体聚类核相等。取费米 2/5 即得 [Regnault、Bernevig 与 Haldane 的原猜想](https://arxiv.org/pdf/0901.2121#page=4)。第 22 至 24 节独立计数并给出一组显式图多项式基。[复算说明](VERIFICATION.md#a08)

**[精简投影与局域接触算符](papers/01-jain.md#reduction)**　保留低于 p−1 的二体排斥，在三至六体的 3p−3、6p−2、10p、15p+3 处各排斥一个多重态。[接触积分](papers/01-jain.md#contact)在整个最低朗道能级上逐项还原这些投影。固定 N<sub>φ</sub> ≥ 5p+1，同时匹配二至六粒子的核，最少需要 ⌊(p−1)/2⌋+4 个正投影多重态。[任意 p 的系数表生成程序](checks/series_contact.py) · [2/5 系数表](checks/contact_tables/)

**[单个旋转平均算符](papers/01-jain.md#rotation)**　n ≥ 3 时，一种六体检验足以在闭壳磁通下选出唯一零模。单个算符可以排斥很多多重态。在 2/5、N = 12 时，它排斥 **197 个**多重态，而精简模型在三至六体共用 **4 个**。增加 h ≥ 0 个磁通后，n ≥ 4+5h 仍保证等核。六个费米子在 N<sub>φ</sub> = 12 时，两者分别留下 36 和 28 个态。[精确比较](VERIFICATION.md#rotation)

**[固定截断下六体是必要的](papers/01-jain.md#minimality)**　固定 p 和任意有限的相对角动量上限 T。在每个充分大的闭壳层上，若旋转不变的相互作用最高只到五体，且以投影 Jain 态为本征态，上述 **⌊(N+2)/4⌋ 个单态就必须全部同能**。即使不同体数的项可以相消、各尺寸的系数可以独立选取，结论仍成立。若各体数共用截断 T，则 T ≥ 15p+3 时最低体数恰为六。T < 15p+3 时，任意体数均无法唯一选出目标态。[复算说明](VERIFICATION.md#a05)

**[整个序列的单准空穴](papers/02-charged.md#singlehole)**　取 N = 2n+1、N<sub>φ</sub> = (2p+1)n−1、n ≥ 4。局域母模型恰有 **3n 个零模**。两条普通洞支贡献 2n+2 个态，伴随集体激子的空穴再给 n−2 个。[少一个磁通的单准粒子扇区](papers/02-charged.md#singleparticle)从 n ≥ 2 起均无零模，最低 CF 构型的 n+3 个态则全部通过投影。

**[双空穴的完整计数](papers/02-charged.md#twoholes)**　取 N = 2n，闭壳加一磁通。上述局域母模型在 **n ≥ 8 时恰有 (9n²−11n+8)/2 个零模**。n = 2 至 7 时依次为 11、28、60、100、144、189。普通两层像在 n = 2 时有 11 个态，n ≥ 3 时有 C(2n+2,2) 个态。[精确复算](VERIFICATION.md#series)

**[整个序列的静态消元](papers/03-schur.md#kernel)**　对式 (D.1) 的两层接触模型取 Schur 补，n ≥ 2 时单空穴恰保留 **2n+2 个零模**。在大相对角动量下，[谱宽首次不衰减的体数](papers/03-schur.md#threshold)在 p = 1、2 时为五，p ≥ 3 时为四。2/9 的[四体谱宽有不同的奇偶极限](papers/03-schur.md#widths)。[核对与适用范围](VERIFICATION.md#series)

**[有限球面 Laughlin 态的轨道纠缠谱计数](papers/04-laughlin-oes.md#bound)**　对任意 ν = 1/m 证明单次轨道切割的分拆数上界。**[玻色 1/2](papers/04-laughlin-oes.md#bosons) 和[费米 1/3](papers/04-laughlin-oes.md#fermions)** 在任意有限粒子数、任意切口和全部分块上达到上界。计数对象是含重数的非零本征值。

## Papers · 研究稿

**Four papers in English and Chinese** · [Reading guide](pdf/overview-en.pdf) · [Collected papers](pdf/FQHE-en.pdf) · [References](CITATIONS.md) · [Checks](VERIFICATION.md)

**四篇中英文研究稿** · [四页导读](pdf/overview-zh.pdf) · [中文合订本](pdf/FQHE-zh.pdf) · [文献与范围](CITATIONS.md) · [复算与编译](VERIFICATION.md)

| Paper | English PDF | 中文 PDF | Online · 在线阅读 | LaTeX |
|---|---|---|---|---|
| I | [Exact six-body parent Hamiltonians for the two-level Jain sequence](pdf/01-jain.en.pdf) | [两层 Jain 序列的精确六体母哈密顿量](pdf/01-jain.pdf) | [English](papers/01-jain.en.md) · [中文](papers/01-jain.md) | [EN](papers/01-jain/en.tex) · [中文](papers/01-jain/zh.tex) |
| II | [Charged excitations and local constraints for the fully projected Jain state](pdf/02-charged.en.pdf) | [完全投影 Jain 态的带电激发与局域约束](pdf/02-charged.pdf) | [English](papers/02-charged.en.md) · [中文](papers/02-charged.md) | [EN](papers/02-charged/en.tex) · [中文](papers/02-charged/zh.tex) |
| III | [Landau-level elimination and long-range many-body pseudopotentials](pdf/03-schur.en.pdf) | [高朗道能级消元与多体赝势的长程尾部](pdf/03-schur.pdf) | [English](papers/03-schur.en.md) · [中文](papers/03-schur.md) | [EN](papers/03-schur/en.tex) · [中文](papers/03-schur/zh.tex) |
| IV | [Orbital entanglement counting for Laughlin states on finite spheres](pdf/04-laughlin-oes.en.pdf) | [有限球面 Laughlin 态的轨道纠缠谱计数](pdf/04-laughlin-oes.pdf) | [English](papers/04-laughlin-oes.en.md) · [中文](papers/04-laughlin-oes.md) | [EN](papers/04-laughlin-oes/en.tex) · [中文](papers/04-laughlin-oes/zh.tex) |

[Human and AI contributions · 贡献说明](AI_CONTRIBUTIONS.md) — ChatGPT contributed to the derivations and writing. These working papers are open for review. 本辑为供复核的研究稿，ChatGPT 参与了推导与写作。

## Results

Each result links to the proof in both languages. C(a,b) denotes a binomial coefficient. The first four pages of each collected PDF form a clickable index. 下面每项均可跳至中英文推导。C(a,b) 表示二项式系数。合订本前四页可点击跳转。

**I–III** · N<sub>φ</sub> = 2Q is the spherical flux, N<sub>φ</sub><sup>∗</sup> = 2Q<sup>∗</sup> = N<sub>φ</sub>−p(N−1) the effective flux and N<sub>φ,0</sub> = p(2n−1)+n−2 the reference flux for a closed shell of 2n particles. For a group of k particles in the LLL, J is the group angular momentum, M its magnetic quantum number and m = kQ−J the relative angular momentum.

前三篇用 N<sub>φ</sub> = 2Q 表示球面磁通，N<sub>φ</sub><sup>∗</sup> = 2Q<sup>∗</sup> = N<sub>φ</sub>−p(N−1) 表示有效磁通，N<sub>φ,0</sub> = p(2n−1)+n−2 表示 2n 粒子的闭壳参考磁通。最低朗道能级内，k 粒子组的总轨道角动量为 J，磁量子数为 M，相对角动量为 m = kQ−J。

### I · Two-level Jain sequence · 两层 Jain 序列

**[Interaction · 相互作用](papers/01-jain.md#functional)**　[English](papers/01-jain.en.md#functional)

For k = 2, 3, 4, 5 exclude m below (p−1, 3p−1, 6p, 10p+1), respectively. At k = 6 impose the following condition at m = 15p+3 with Eq. (16) defining the coefficients. 二至五体排斥上述阈值以下的所有通道。六体只在 m = 15p+3 施加下式，系数定义见式 (16)。

> (3p+1)² a₁₁ + (9p³+43p²+19p+1) a₀₁ − 4(p−1)²(2p+1) a₀₀ = 0

| ID | English | 中文 |
|---|---|---|
| A01 · [Lean](lean/COVERAGE.md#a01) | [**Unique densest zero mode**](papers/01-jain.en.md#parent) · On the sphere with N = 2n ≥ 4 and integer p ≥ 1, the fully projected two-level Jain state is the unique zero mode at flux N<sub>φ</sub> = p(N−1)+n−2. No zero mode exists below N<sub>φ</sub>. Even p gives fermions and odd p gives bosons. | [**唯一最密零模**](papers/01-jain.md#parent) · 球面上 N = 2n ≥ 4，p 为正整数。磁通 N<sub>φ</sub> = p(N−1)+n−2 时，完全投影的两层 Jain 态是唯一零模。更低磁通无零模。偶 p 为费米子，奇 p 为玻色子。 |
| A02 · [Lean](lean/COVERAGE.md#a02) | [**Full clustering kernel**](papers/01-jain.en.md#clustering) · At the target flux, the two- through five-body constraints leave exactly floor((N+2)/4) singlets. The projected states at integer q ≥ 1, rescaled by Δ to the power p−q, span this kernel. All higher clustering bounds of the same sequence leave it unchanged. | [**聚类约束的完整核**](papers/01-jain.md#clustering) · 在目标磁通，二至五体约束恰好留下 floor((N+2)/4) 个旋转单态。它们由各正整数 q 的投影态乘以 Δ 的 p−q 次幂张成。加入同一系列的全部重合阶下界也不会缩小这个空间。 |
| A03 · [Lean](lean/COVERAGE.md#a03) | [**Rank of the six-body constraint**](papers/01-jain.en.md#geometry) · Let d = floor((N+2)/4). For N ≥ 6 the dual consists of polynomials of degree at most d satisfying 2f′(0)+nf(0) = 0. Six-body measurements span precisely the subspace with f(3+1/p) = 0 and hence have rank d−1. | [**六体条件的秩**](papers/01-jain.md#geometry) · 取 d = floor((N+2)/4)。当 N ≥ 6 时，候选空间的对偶由次数至多 d、满足 2f′(0)+nf(0) = 0 的多项式表示。六体测量恰好张满 f(3+1/p) = 0 的子空间，秩为 d−1。 |
| A04 | [**Selected amplitudes**](papers/01-jain.en.md#transfer) · For any p,q ≥ 1 and n ≥ 3, two 2 × 2 matrices give all root-normalized R,S word amplitudes of Eq. (7). The target has q = p. This covers only the specified paired exponents. | [**指定构型的振幅**](papers/01-jain.md#transfer) · 任意 p,q ≥ 1、n ≥ 3，式 (7) 的 R、S 串由两个 2 × 2 矩阵给出，目标态取 q = p。仅限指定成对指数，按根系数归一化。 |
| A05 | [**Six-body minimality at fixed cutoff**](papers/01-jain.en.md#minimality) · Fix an integer p ≥ 1 and a relative angular momentum cutoff T. On every sufficiently large closed shell, any rotationally invariant interaction of order at most five having the projected Jain state as an eigenstate gives the same energy to all ⌊(N+2)/4⌋ singlets of A02. The coefficients may have either sign and vary independently with size. With a common cutoff, six bodies suffice to make the target a nondegenerate eigenstate for T ≥ 15p+3. Below that value no body order suffices. | [**固定截断下六体最小性**](papers/01-jain.md#minimality) · 固定正整数 p 和相对角动量上限 T。对每个充分大的闭壳层，若旋转不变、最高五体的相互作用以投影 Jain 态为本征态，同能空间必包含 A02 的全部 ⌊(N+2)/4⌋ 个单态。允许正负抵消和逐尺寸选取系数。各体数共同截断时，T ≥ 15p+3 时用六体即可使目标态成为非简并本征态。低于该值时任何体数都不够。 |
| A06 | [**Minimum equal-kernel list**](papers/01-jain.en.md#reduction) · At every flux the pair exclusions and one multiplet each at 3p−3, 6p−2, 10p and 15p+3 give the same kernel. Matching all kernels from two through six particles at one N<sub>φ</sub> ≥ 5p+1 requires exactly ⌊(p−1)/2⌋+4 positive multiplet projectors. Section 14 gives separate hypotheses for uniqueness on closed shells alone. | [**等核模型的最少项数**](papers/01-jain.md#reduction) · 保留原二体排斥及三至六体在 3p−3、6p−2、10p、15p+3 各一个多重态，任意磁通等核。在同一 N<sub>φ</sub> ≥ 5p+1 同时匹配二至六粒子的核，最少需 ⌊(p−1)/2⌋+4 个正投影多重态。只要求闭壳唯一时，另见第 14 节的条件。 |
| A07 | [**Explicit local contact operators**](papers/01-jain.en.md#contact) · For every integer p ≥ 1, contact derivatives reproduce the reduced operator on the full LLL. Retain the pair terms and use orders 3p−3, 6p−2, 10p, 15p+3. The full and reduced models can have different positive spectra. | [**显式局域接触算符**](papers/01-jain.md#contact) · 对每个正整数 p，接触导数在整个最低朗道能级逐项还原精简算符。保留二体项，另用 3p−3、6p−2、10p、15p+3 阶导数。完整模型与精简模型的非零谱可以不同。 |
| A08 | [**Singlets squeezed from the Jain root**](papers/01-jain.en.md#squeezing) · On every closed shell the singlets dominated by the Jain root form exactly the clustering kernel of A02. At p = 2 this proves the 2009 counting conjecture of Regnault, Bernevig and Haldane. Graph polynomials indexed by the maximum number of pairs give an independent proof and an explicit basis. | [**Jain 根构型下的受挤压单态**](papers/01-jain.md#squeezing) · 任意闭壳层上，Jain 根支配的旋转单态空间恰等于 A02 的聚类核。取 p = 2 即证 Regnault、Bernevig 与 Haldane 的 2009 年计数猜想。按最多配对数构造的图多项式给出独立证明及一组显式基。 |
| A09 | [**Rotational averaging at fixed total degree**](papers/01-jain.en.md#rotation) · At closure N = 2n, n ≥ 3, the rotational average of one six-body test at degree 15p+3 has the kernel of A01. For n = 2 use four bodies at degree 6p. With h ≥ 0 extra flux units, n ≥ 4+5h suffices for the six-body test. At p = 2, n = 3, h = 1 the dimensions are 36 and 28, respectively. | [**固定总次数的旋转平均**](papers/01-jain.md#rotation) · 闭壳 N = 2n，n ≥ 3 时，固定次数 15p+3 的六体检验旋转平均后与 A01 等核。n = 2 改用四体次数 6p。增加 h ≥ 0 个磁通后，n ≥ 4+5h 是六体等核的充分条件。p = 2、n = 3、h = 1 时两核维数为 36 和 28。 |

### II · Charged sectors of the Jain sequence · 两层 Jain 序列的带电扇区

For every p ≥ 1 start with N = 2n particles at flux N<sub>φ,0</sub> = p(2n−1)+n−2. We can [recover the CF amplitudes](papers/02-charged.en.md#inversion) in the lowest quasihole and quasiparticle branches even when several flux quanta are added or removed, within the ranges in B02. Adding one quantum creates two quasiholes. For n ≥ 4, any [fixed positive local terms with flux-independent highest-weight tests](papers/02-charged.en.md#support) that individually annihilate every sufficiently large closed shell must retain extra zero modes beyond the entire two-level CF image.

对每个 p ≥ 1，从 N = 2n、N<sub>φ,0</sub> = p(2n−1)+n−2 的闭壳层出发。在 B02 给出的范围内，即使增减多个磁通量子，仍能从最低准空穴和准粒子分支的电子态[反推出 CF 振幅](papers/02-charged.md#inversion)。增加一个磁通量子产生两个准空穴。当 n ≥ 4 时，只要[最高权条件与磁通无关的局域正项](papers/02-charged.md#support)逐项湮灭所有充分大的闭壳层 Jain 态，在全部两层 CF 投影像之外就必然还有额外零模。

The counts use H of Paper I or its equal-kernel reduction. The test in A09 can leave extra states at higher flux. 这里采用第一篇的 H 或等核精简模型。加磁通后，A09 的检验可能留下额外零模。

**B03** and **B07** count the one- and two-hole kernels for the specified parent. **C01** gives a lower bound for the broader class of fixed positive local terms, for any fixed hole number. B03、B07 给出指定母模型的单、双空穴完整计数。C01 给出更一般的固定局域正项在任意固定空穴数的下界。[证书与复算 · Certificates](VERIFICATION.md#series)

| ID | English | 中文 |
|---|---|---|
| B01 | [**Injectivity on two levels**](papers/02-charged.en.md#injection) · At fixed p ≥ 1, effective flux N<sub>φ</sub><sup>∗</sup> ≥ 0 and N ≥ N<sub>φ</sub><sup>∗</sup>+4, multiplication by Δᵖ followed by exact projection is injective on the full two-level CF space for either parity of N. | [**两层投影的单射性**](papers/02-charged.md#injection) · 固定 p ≥ 1。有效磁通 N<sub>φ</sub><sup>∗</sup> ≥ 0、N ≥ N<sub>φ</sub><sup>∗</sup>+4 时，两层 CF 态乘 Δᵖ 再完全投影的映射单射。奇偶粒子数均适用。 |
| B02 | [**Inverting the lowest CF branches**](papers/02-charged.en.md#inversion) · From N = 2n at closure the lowest branches have dimensions C(n+d+1,2d) for d added flux units with 1 ≤ d ≤ n+1 and C(n+3−d,2d) for d removed with n ≥ 3d, d ≥ 1. CF amplitudes can be recovered for every p. | [**最低 CF 分支的反演**](papers/02-charged.md#inversion) · 从 N = 2n 的闭壳加 d 个磁通，最低分支维数为 C(n+d+1,2d)，1 ≤ d ≤ n+1。减 d 个磁通时为 C(n+3−d,2d)，n ≥ 3d、d ≥ 1。对每个 p 均可恢复 CF 系数。 |
| B03 | [**Complete single-hole kernel**](papers/02-charged.en.md#singlehole) · At N = 2n+1, N<sub>φ</sub> = (2p+1)n−1 and n ≥ 4 the local parent has exactly 3n zero modes. The two ordinary CF hole branches and the hole with a collective exciton have L = (n+1)/2, (n−1)/2, (n−3)/2, respectively. | [**单准空穴的全部零模**](papers/02-charged.md#singlehole) · N = 2n+1、N<sub>φ</sub> = (2p+1)n−1、n ≥ 4 时，局域母模型恰有 3n 个零模。两条普通洞支与带集体激子的空穴分别给 L = (n+1)/2、(n−1)/2、(n−3)/2。 |
| B04 | [**No single-quasiparticle zero mode**](papers/02-charged.en.md#singleparticle) · For N = 2n+1, N<sub>φ</sub> = (2p+1)n−2 and n ≥ 2 the local parent has trivial kernel. The lowest CF occupation (n−1,n+1,1) retains all n+3 states at L = (n+2)/2. This gives no energy ordering. | [**单准粒子扇区无零模**](papers/02-charged.md#singleparticle) · N = 2n+1、N<sub>φ</sub> = (2p+1)n−2、n ≥ 2 时局域母模型无零模。最低 CF 构型 (n−1,n+1,1) 投影后保留 L = (n+2)/2 的 n+3 个态。能谱排序待定。 |
| B05 | [**Two extra exciton branches**](papers/02-charged.en.md#excitons) · At N = 2n ≥ 8, N<sub>φ</sub> = p(2n−1)+n−1, coherent promotion from the second to the third CF level gives two extra zero-mode multiplets, L = n−2 and n−3, of total dimension 4n−8 modulo the full two-level image. | [**两条额外激子支**](papers/02-charged.md#excitons) · N = 2n ≥ 8、N<sub>φ</sub> = p(2n−1)+n−1 时，从第二层向第三层做相干提升，在完整两层 CF 像之外得到 L = n−2 和 n−3 两支零模，共 4n−8 个独立方向。 |
| B06 | [**Exact counts at small sizes**](papers/02-charged.en.md#smallshells) · For every p the N = 7 single hole has ten zero modes. The N = 8 two-hole sector has 60 zero modes, including 45 ordinary states and 2V₂ ⊕ V₁ ⊕ 2V₀ beyond them. | [**小尺寸的逐自旋计数**](papers/02-charged.md#smallshells) · 对每个 p，N = 7 的单空穴有 10 个零模。N = 8 的双空穴有 60 个零模，两层像占 45 个，其余 15 个为 2V₂ ⊕ V₁ ⊕ 2V₀。 |
| B07 | [**Complete two-hole count**](papers/02-charged.en.md#twoholes) · At N = 2n with one added flux the counts are 11, 28, 60, 100, 144, 189 for n = 2,…,7 and (9n²−11n+8)/2 for n ≥ 8. Equations (B.30), (B.33) give every spin multiplicity. | [**双空穴的完整计数**](papers/02-charged.md#twoholes) · N = 2n 闭壳加一磁通，n = 2,…,7 时零模数依次为 11、28、60、100、144、189。n ≥ 8 时恰为 (9n²−11n+8)/2。式 (B.30)、(B.33) 给出各自旋重数。 |
| C01 | [**Many-hole bound for positive terms**](papers/02-charged.en.md#support) · Use flux-independent linear conditions on highest weights. If each positive term kills all sufficiently large closed shells, two holes have at least (9n²−11n+8)/2 zero modes for n ≥ 4. At fixed hole number Nₕ the dimension ratio to the two-level image has limit inferior at least (3/2)<sup>Nₕ</sup>. See (B.44), (B.57). | [**局域正项的多空穴下界**](papers/02-charged.md#support) · 取与磁通无关的最高权线性条件。若相应正项逐项湮灭所有充分大的闭壳，则 n ≥ 4 时双空穴至少有 (9n²−11n+8)/2 个零模。固定空穴数 Nₕ，零模与两层投影像的维数比下极限至少为 (3/2)<sup>Nₕ</sup>。见 (B.44)、(B.57)。 |
| C02 | [**Degeneracy with signed terms**](papers/02-charged.en.md#locality) · Assume rotation invariance and fixed body and relative angular momentum cutoffs. Up to scalars, each local matrix entry in fixed highest-weight bases follows one algebraic branch in flux with no separate N dependence. If all large closed shells are eigenstates, at large n at least 3n one-hole and (9n²−11n+8)/2 two-hole states share the respective energies, which need not be minimal. | [**允许正负抵消时的简并**](papers/02-charged.md#locality) · 旋转不变，体数与相对角动量截断固定。除标量外，每个局域矩阵元在固定最高权基下沿同一磁通代数函数分支，不另依赖 N。若所有充分大的闭壳态都是本征态，则充分大时单、双空穴各至少有 3n、(9n²−11n+8)/2 个态同能。此能量未必最低。 |

### III · Static Schur complement · 静态 Schur 补

The variational kernel identity holds for any finite positive operator. For the stated pair contacts the CF identification requires N<sub>φ</sub>−p(N−1) ≥ 0. The long-range bounds hold at fixed p. Only p = 2 uses the original TK interaction and its quoted numerical constants.

消元的核恒等式适用于任意有限维正半定算符。对本文接触模型，两层 CF 解释要求 N<sub>φ</sub>−p(N−1) ≥ 0。长程下界对每个固定 p 成立，原 TK 模型的具体数值仅用于 p = 2。

| ID | English | 中文 |
|---|---|---|
| D01 | [**Static effective operator**](papers/03-schur.en.md#elimination) · Use pair contacts through relative degree p−1 in two degenerate physical Landau levels. Minimization at fixed LLL amplitude gives S = A − B D⁺ B†. At p = 2 we use TK normalization. | [**静态有效算符**](papers/03-schur.md#elimination) · 两条简并物理朗道能级上的两体接触项取相对总次数至 p−1 的全部系数。固定全 LLL 振幅做极小化，得到 S = A − B D⁺ B†。p = 2 取 TK 定标。 |
| D02 | [**Exact kernel after elimination**](papers/03-schur.en.md#kernel) · For N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−p(N−1) ≥ 0, ker S equals the projected two-level CF image. Its dimension is C(2N<sub>φ</sub><sup>∗</sup>+4,N) for N ≥ N<sub>φ</sub><sup>∗</sup>+4. For n ≥ 2 the closed shell is unique, the single quasihole has 2n+2 states and the single quasiparticle has no zero mode. | [**消元后的精确零模**](papers/03-schur.md#kernel) · 有效磁通 N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−p(N−1) ≥ 0 时，ker S 恰为两层 CF 投影像。N ≥ N<sub>φ</sub><sup>∗</sup>+4 时维数为 C(2N<sub>φ</sub><sup>∗</sup>+4,N)。n ≥ 2 时闭壳唯一，单准空穴恰有 2n+2 态，单准粒子无零模。 |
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
