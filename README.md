# FQHE Research · 分数量子霍尔研究

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

## Overview

In the composite fermion (CF) description of the fractional quantum Hall effect, two filled Λ levels give the Jain state at ν = 2/5. We construct an [**exact local parent Hamiltonian for the fully projected Jain 2/5 state**](papers/01-jain.en.md#parent) acting entirely within the electronic lowest Landau level (LLL). On the sphere, the Jain state is its unique densest zero mode for every even N ≥ 4.

**[Six-body correlations](papers/01-jain.en.md#clustering)** fix the ground state. The two- through five-body clustering conditions leave ⌊(N+2)/4⌋ rotational singlets. At 2/5, excluding [one multiplet at six-particle relative angular momentum m = 33](papers/01-jain.en.md#functional) selects the Jain state for N ≥ 6. The construction extends to the two-level Jain sequence ν = 2/(2p+1) for all integers p ≥ 1. A positive bulk gap in the thermodynamic limit remains unproved.

**[Quasihole counting at 2/5](papers/02-charged.en.md#singlehole)** reveals an extra branch. For N = 2n+1 electrons at flux 5n−1 with n ≥ 4, the two ordinary CF hole multiplets account for 2n+2 states. The local Hamiltonian has **3n zero modes**. The additional n−2 states form one multiplet in which a collective exciton accompanies the hole.

**[Eliminating the higher Landau level](papers/03-schur.en.md#kernel)** by taking the static Schur complement of the two-level Trugman–Kivelson interaction gives the same closed-shell Jain state and exactly **2n+2 single-quasihole zero modes**. The resulting interaction is long-ranged. The spectral width of its [irreducible five-body pseudopotentials](papers/03-schur.en.md#plane) stays bounded away from zero as relative angular momentum grows.

## 研究概述

在分数量子霍尔效应的复合费米子（CF）图像中，Jain 2/5 态对应两条填满的 Λ 能级。我们在电子的最低朗道能级（LLL）内构造了[**完全投影 Jain 2/5 态的精确局域母哈密顿量**](papers/01-jain.md#parent)。在球面上，只要粒子数 N ≥ 4 且为偶数，Jain 态就是唯一最密零模。

**[六体关联与基态唯一性](papers/01-jain.md#clustering)**　仅对二至五个粒子重合时波函数的消失阶数施加下界，仍会留下 ⌊(N+2)/4⌋ 个旋转单态。对于 N ≥ 6 的 Jain 2/5 态，只需再排斥[六粒子相对角动量 m = 33 通道中的一个多重态](papers/01-jain.md#functional)，就能唯一选出基态。该构造适用于整个两层 Jain 序列 ν = 2/(2p+1)，其中 p 为正整数。热力学极限下是否存在正的体能隙仍未证明。

**[2/5 态的准空穴计数](papers/02-charged.md#singlehole)**　取 N = 2n+1 个电子、磁通 5n−1，n ≥ 4。在两条 Λ 能级中任选一层留下一个空穴，共有 2n+2 个态。局域母哈密顿量恰有 **3n 个零模**。多出的 n−2 个态组成一个多重态，对应一个空穴伴随一个集体激子。

**[消去高朗道能级后的局域性](papers/03-schur.md#kernel)**　对两条电子朗道能级上的 Trugman–Kivelson 相互作用取静态 Schur 补，闭壳层仍得到同一个 Jain 态，单准空穴扇区恰有 **2n+2 个零模**。消元产生了长程相互作用，即使相对角动量任意大，[不可约五体赝势](papers/03-schur.md#plane)的谱宽仍有正的下界。

## Papers · 研究稿

**Three papers in English and Chinese** · [Reading guide](pdf/overview-en.pdf) · [Collected papers](pdf/FQHE-en.pdf) · [References](CITATIONS.md) · [Checks](VERIFICATION.md)

**三篇中英文研究稿** · [三页导读](pdf/overview-zh.pdf) · [中文合订本](pdf/FQHE-zh.pdf) · [文献与范围](CITATIONS.md) · [复算与编译](VERIFICATION.md)

| Paper | English PDF | 中文 PDF | Online · 在线阅读 | LaTeX |
|---|---|---|---|---|
| I | [Exact six-body parent Hamiltonians for the two-level Jain sequence](pdf/01-jain.en.pdf) | [两层 Jain 序列的精确六体母哈密顿量](pdf/01-jain.pdf) | [English](papers/01-jain.en.md) · [中文](papers/01-jain.md) | [EN](papers/01-jain/en.tex) · [中文](papers/01-jain/zh.tex) |
| II | [Charged excitations and local constraints for the fully projected Jain state](pdf/02-charged.en.pdf) | [完全投影 Jain 态的带电激发与局域约束](pdf/02-charged.pdf) | [English](papers/02-charged.en.md) · [中文](papers/02-charged.md) | [EN](papers/02-charged/en.tex) · [中文](papers/02-charged/zh.tex) |
| III | [Landau-level elimination and the long-range tail of the five-body pseudopotential](pdf/03-schur.en.pdf) | [高朗道能级消元与五体赝势的长程尾部](pdf/03-schur.pdf) | [English](papers/03-schur.en.md) · [中文](papers/03-schur.md) | [EN](papers/03-schur/en.tex) · [中文](papers/03-schur/zh.tex) |

[Human and AI contributions · 贡献说明](AI_CONTRIBUTIONS.md) — ChatGPT contributed to the derivations and writing. These working papers are open for review. 本辑为供复核的研究稿，ChatGPT 参与了推导与写作。

## Results

Each result links to the proof in both languages. C(a,b) denotes a binomial coefficient. The first three pages of each collected PDF form a clickable index. 下面每项均可跳至中英文推导。C(a,b) 表示二项式系数。合订本前三页可点击跳转。

### I · Closed shells · 闭壳层

**[Interaction · 相互作用](papers/01-jain.md#functional)**　[English](papers/01-jain.en.md#functional)

For k = 2, 3, 4, 5 exclude m below (p−1, 3p−1, 6p, 10p+1), respectively. At k = 6 impose the following condition at m = 15p+3 with Eq. (16) defining the coefficients. 二至五体排斥上述阈值以下的所有通道。六体只在 m = 15p+3 施加下式，系数定义见式 (16)。

> (3p+1)² a₁₁ + (9p³+43p²+19p+1) a₀₁ − 4(p−1)²(2p+1) a₀₀ = 0

| ID | English | 中文 |
|---|---|---|
| A01 | [**Unique densest zero mode**](papers/01-jain.en.md#parent) · On the sphere with N = 2n ≥ 4 and integer p ≥ 1, the fully projected two-level Jain state is the unique zero mode at flux F = p(N−1)+n−2. No zero mode exists below F. Even p gives fermions and odd p gives bosons. | [**唯一最密零模**](papers/01-jain.md#parent) · 球面上 N = 2n ≥ 4，p 为正整数。磁通 F = p(N−1)+n−2 时，完全投影的两层 Jain 态是唯一零模。更低磁通无零模。偶 p 为费米子，奇 p 为玻色子。 |
| A02 | [**Full clustering kernel**](papers/01-jain.en.md#clustering) · At the target flux, the two- through five-body constraints leave exactly floor((N+2)/4) singlets. The projected states at integer q ≥ 1, rescaled by Δ to the power p−q, span this kernel. All higher clustering bounds of the same sequence leave it unchanged. | [**聚类约束的完整核**](papers/01-jain.md#clustering) · 在目标磁通，二至五体约束恰好留下 floor((N+2)/4) 个旋转单态。它们由各正整数 q 的投影态乘以 Δ 的 p−q 次幂张成。加入同一系列的全部重合阶下界也不会缩小这个空间。 |
| A03 | [**Rank of the six-body constraint**](papers/01-jain.en.md#geometry) · Let d = floor((N+2)/4). For N ≥ 6 the dual consists of polynomials of degree at most d satisfying 2f′(0)+nf(0) = 0. Six-body measurements span precisely the subspace with f(3+1/p) = 0 and hence have rank d−1. | [**六体条件的秩**](papers/01-jain.md#geometry) · 取 d = floor((N+2)/4)。当 N ≥ 6 时，候选空间的对偶由次数至多 d、满足 2f′(0)+nf(0) = 0 的多项式表示。六体测量恰好张满 f(3+1/p) = 0 的子空间，秩为 d−1。 |
| A04 | [**Selected amplitudes**](papers/01-jain.en.md#transfer) · For p = 2 and n ≥ 3, products of two fixed 2 × 2 matrices give every root-normalized amplitude indexed by an R,S word in Eq. (7). This representation covers a specified family of paired exponents. | [**指定构型的振幅**](papers/01-jain.md#transfer) · p = 2、n ≥ 3 时，式 (7) 的每个 R、S 串的归一化系数都由两个固定的 2 × 2 矩阵相乘给出。该表示只覆盖指定的成对指数构型。 |

### II · Charged sectors at 2/5 · 带电扇区

Start with a closed shell of N = 2n electrons at flux F₀ = 5n−4. We [recover the CF amplitudes](papers/02-charged.en.md#inversion) from the projected electronic wave function in the lowest quasihole and quasiparticle branches. Adding one flux quantum creates two quasiholes. Any [fixed positive local constraints](papers/02-charged.en.md#support) that individually annihilate every sufficiently large closed shell must retain extra zero modes beyond the lowest CF branch.

从 N = 2n 个电子、磁通 F₀ = 5n−4 的闭壳层出发。对最低的准空穴和准粒子分支，我们可以从投影后的电子波函数[反推出各个 CF 构型的振幅](papers/02-charged.md#inversion)。增加一个磁通量子会产生两个准空穴。只要[固定的局域正项](papers/02-charged.md#support)逐项湮灭所有充分大的闭壳层 Jain 态，最低 CF 分支之外就必然还有额外零模。

**B03** gives an exact count. **C01** gives a lower bound. B03 为精确计数，C01 为下界。

| ID | English | 中文 |
|---|---|---|
| B01 | [**Injectivity on two levels**](papers/02-charged.en.md#injection) · For effective flux m ≥ 0 and N ≥ m+4, multiplication by the squared Jastrow factor followed by exact projection is injective on the full two-level CF space, for even or odd N. | [**两层投影的单射性**](papers/02-charged.md#injection) · 有效磁通 m ≥ 0，电子数 N ≥ m+4 时，任意两层 CF 态乘两重 Jastrow 因子再完全投影，所有线性独立关系都保留。奇偶粒子数均适用。 |
| B02 | [**Inverting the lowest CF branches**](papers/02-charged.en.md#inversion) · Starting with 2n electrons, the lowest branch has dimension C(n+d+1,2d) for d added flux quanta with 1 ≤ d ≤ n+1, and C(n+3−d,2d) for d removed with n ≥ 3d and d ≥ 1. The electronic state determines all CF amplitudes in either branch. | [**最低 CF 分支的反演**](papers/02-charged.md#inversion) · 从 2n 个电子的闭壳加 d 个磁通，最低分支维数为 C(n+d+1,2d)，1 ≤ d ≤ n+1。减 d 个磁通时为 C(n+3−d,2d)，n ≥ 3d、d ≥ 1。两侧均能从电子态恢复 CF 系数。 |
| B03 | [**Complete single-hole kernel**](papers/02-charged.en.md#singlehole) · For N = 2n+1, F = 5n−1 and n ≥ 4 the six-body model has exactly 3n zero modes. A hole in the upper level, a hole in the lower level and a hole with a collective exciton give one multiplet each at L = (n+1)/2, (n−1)/2 and (n−3)/2, respectively. | [**单空穴的全部零模**](papers/02-charged.md#singlehole) · 六体模型在 N = 2n+1、F = 5n−1、n ≥ 4 时恰有 3n 个零模。L = (n+1)/2、(n−1)/2、(n−3)/2 各一套，分别来自上层洞、下层洞和带集体激子的空穴。 |
| B04 | [**No single-quasiparticle zero mode**](papers/02-charged.en.md#singleparticle) · At N = 2n+1, F = 5n−2 and n ≥ 4 the six-body kernel is trivial. Projection preserves all n+3 states of the lowest CF configuration (n−1,n+1,1) at L = (n+2)/2. Their energy ordering remains undetermined. | [**单粒子扇区无零模**](papers/02-charged.md#singleparticle) · N = 2n+1、F = 5n−2、n ≥ 4 时，六体模型的核为零。最低 CF 构型 (n−1,n+1,1) 投影后保留 L = (n+2)/2 的 n+3 个态。此结论不确定它们的能谱排序。 |
| B05 | [**Two extra exciton branches**](papers/02-charged.en.md#excitons) · At N = 2n ≥ 8 and F = 5n−3 a coherent promotion from the second to the third CF level produces zero modes at L = n−2 and n−3. They supply 4n−8 independent directions modulo the full two-level image. | [**两条额外激子支**](papers/02-charged.md#excitons) · N = 2n ≥ 8、F = 5n−3 时，将第二层的一个 CF 相干地提升到第三层，可在全部两层投影像之外构造 L = n−2 和 n−3 两套零模，共 4n−8 个独立方向。 |
| C01 | [**Two-hole lower bound**](papers/02-charged.en.md#support) · If fixed positive local terms individually annihilate every sufficiently large closed shell, adding one flux at N = 2n ≥ 8 gives at least C(2n+2,2)+4n−8 zero modes. The lowest CF branch contains only C(n+2,2) states. | [**双空穴零模下界**](papers/02-charged.md#support) · 若固定局域正项逐项湮灭所有充分大的闭壳态，则 N = 2n ≥ 8 加一磁通后，零模数至少为 C(2n+2,2)+4n−8。最低 CF 分支只有 C(n+2,2) 个态。 |
| C02 | [**Degeneracy with signed terms**](papers/02-charged.en.md#locality) · With fixed body and angular momentum cutoffs and one algebraic branch across fluxes, the closed-shell eigenstate condition for all large n forces degeneracies of at least 3n for one hole and C(2n+2,2)+4n−8 for two holes at large n. The common energy need not be minimal. | [**允许正负抵消时的简并**](papers/02-charged.md#locality) · 固定体数和相对角动量上限，跨磁通使用同一代数分支。若所有充分大的闭壳态都是本征态，则充分大时单空穴至少有 3n 个态同能，双空穴至少有 C(2n+2,2)+4n−8 个态同能。该能量未必最低。 |

### III · Static elimination · 静态消元

| ID | English | 中文 |
|---|---|---|
| D01 | [**Static effective operator**](papers/03-schur.en.md#elimination) · For the two-level Trugman–Kivelson interaction, minimizing over higher-level components at fixed lowest-level amplitude gives S = A − B D⁺ B†, with D⁺ the Moore–Penrose inverse. The full norm is unconstrained. | [**静态有效算符**](papers/03-schur.md#elimination) · 对两条简并电子朗道能级的 TK 相互作用，固定最低层分量并对其余分量极小化，得到 S = A − B D⁺ B†。这里 D⁺ 是广义逆。该极小化没有固定全态的范数。 |
| D02 | [**Exact kernel after elimination**](papers/03-schur.en.md#kernel) · For finite positive semidefinite H, ker S = P(ker H). In the two-level TK model this gives a unique projected Jain state at closure and the two ordinary hole multiplets, totaling 2n+2 states, in the single-hole sector. | [**消元后的精确零模**](papers/03-schur.md#kernel) · 有限维正半定 H 满足 ker S = P(ker H)。在两层 TK 模型中，闭壳只剩一个投影 Jain 态，单空穴保留两个普通洞多重态，共 2n+2 个态。 |
| D03 | [**Nonadditivity at infinite separation**](papers/03-schur.en.md#sphere) · For five electrons in two clusters at opposite poles, the mixed energy difference tends to 54130344250743 / 935358180945625, about 0.05787125, at infinite separation. This fixed-particle limit does not measure a thermodynamic gap. | [**无限远仍有能量差**](papers/03-schur.md#sphere) · 固定五个电子，球面南北两簇相距趋于无穷时，混合能量差趋于 54130344250743 / 935358180945625，约为 0.05787125。这里固定粒子数，不能据此读出热力学能隙。 |
| D04 | [**Persistent five-body spectral width**](papers/03-schur.en.md#plane) · With planar V₁ = 1, subtracting all lower-body contributions leaves spectral width greater than 0.05787 in every connected five-body block at relative angular momentum m ≥ 200. Even separate scalar shifts in each block cannot restore exponential decay. | [**五体谱宽不衰减**](papers/03-schur.md#plane) · 平面取 V₁ = 1，扣除全部低体贡献后，每个相对角动量 m ≥ 200 的不可约五体块谱宽均大于 0.05787。即使逐块平移能量，也无法得到指数衰减的尾部。 |
