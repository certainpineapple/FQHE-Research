# FQHE Research · 分数量子霍尔研究

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

[English guide](pdf/overview-en.pdf) · [中文导读](pdf/overview-zh.pdf) · [Collected papers](pdf/FQHE-en.pdf) · [中文合订本](pdf/FQHE-zh.pdf) · [Results by ID · 按编号查证明](RESULTS.md) · [JK & HC · 投影与母模型](JK.md)

**12 bilingual papers · 94 results · [Lean 4 proofs for 37 results](lean/COVERAGE.md)**

**中英双语研究稿 12 篇 · 共 94 项结论 · [其中 37 项有完整 Lean 证明](lean/COVERAGE.md)**

## Overview

**Exact local parent Hamiltonians for fully projected Jain states.** On the sphere the [two-level sequence](RESULTS.md#a01) at **ν = 2/(2p+1)**, including **2/5**, has a unique densest zero mode for every integer p ≥ 1. Six-body interactions suffice and are minimal. For the [three-level sequence](RESULTS.md#k01) at **ν = 3/(3p+1)** the minimum is ten at **3/7** and six for **p ≥ 3**. These minima apply on sufficiently large closed shells with a uniform finite relative angular momentum cutoff and the same rotational scalar on every group of a given size. At [bosonic 3/4](RESULTS.md#k04) the lower bound concerns the specified determinant family only.

**How local terms distinguish different projections.** At ν = 2/(2p+1) with positive even p, [Jain–Kamilla (JK), full and one-factor hard-core (HC) projection](JK.md) have the same two- through five-electron constraints. A single six-body multiplet at M = 15p+3 selects a unique densest state at each point of a continuous family. Separate fixed points have exponentially small overlap in the thermodynamic limit. At [3/7](RESULTS.md#jk12), requiring a pole-free state in the specified two-parameter prescription leaves only three choices. More general continuous paths exist.

**Degeneracy and gap bounds on the 3/7 torus.** For N = 3n with n ≥ 4, [three contact Hamiltonians](RESULTS.md#n01) each have **77 zero modes**. The seven Jain states and the full kernel have the same mean Chern response. A [local three-electron measurement](RESULTS.md#n02) distinguishes the seven from their orthogonal complement. At fixed shape, magnetic length and coupling strengths, the [first positive energy](RESULTS.md#n03) above all 77 modes is at most **C/N²** for the ten-body and combined nine- and ten-body models. An [added thirteen-body channel](RESULTS.md#n05) selects the seven at fixed shape on sufficiently large shells. The gap of that modified model and the gap at the physical two-level Jain point remain open.

## 研究概述

**完全投影 Jain 态的精确局域母哈密顿量。** 在球面上，[两层序列](RESULTS.md#a01) **ν = 2/(2p+1)** 对每个正整数 p 都有唯一最密零模，包含 **2/5**。选出该态所需的最小体数是六。[三层序列](RESULTS.md#k01) **ν = 3/(3p+1)** 在 **3/7** 需要十体，**p ≥ 3** 时降至六体。这些最小体数结论适用于充分大的闭壳，要求相对角动量截断统一有限，同一体数的各组施加相同的旋转标量相互作用。[玻色 3/4](RESULTS.md#k04) 的必要性结论限于指定的行列式切片族。

**局域相互作用如何区分投影。** 在正偶数 p 的 ν = 2/(2p+1) 序列上，[Jain–Kamilla（JK）、完全投影和单幂硬核投影（HC）](JK.md)共用二至五体约束。改变 M = 15p+3 的一个六体多重态，就能沿连续曲线逐点选出唯一最密零模。曲线上不同固定点的重叠振幅随粒子数指数衰减。[3/7](RESULTS.md#jk12) 在指定的双参数投影下只有三个无极点的选择，放宽投影规则仍有连续路径。

**3/7 环面上的简并与能隙。** 取 N = 3n、n ≥ 4，[三种接触模型](RESULTS.md#n01)各有 **77 个零模**。其中的 Jain 七维与完整核有相同的平均陈响应。[局域三电子测量](RESULTS.md#n02)可区分这七维与其在核内的正交补。固定环面形状、磁长和耦合强度，十体模型及九加十体模型在全部 77 个零模以上的[第一正能量](RESULTS.md#n03)至多为 **C/N²**。固定形状下，[加入十三体通道](RESULTS.md#n05)可在充分大的闭壳上选出 Jain 七维。修正模型的能隙和两层物理 Jain 点的能隙均未确定。

[Derivations · 技术附录](supplement/README.md) · [Finite checks · 有限矩阵复算](supplement/CHECKS.md) · [Internal review and scope · 交叉审查及适用范围](supplement/REVIEW.md)

| Physics · 物理主题 | English | 中文 |
|---|---|---|
| Exact parents and minimum interaction order · 母哈密顿量与最小体数 | [I](papers/01-jain.en.md) · [II](papers/jain-three.en.md) | [I](papers/01-jain.md) · [II](papers/jain-three.md) |
| Charged sectors, locality and entanglement · 激发、局域性与纠缠 | [III](papers/02-charged.en.md) · [IV](papers/03-schur.en.md) · [V](papers/05-edge.en.md) | [III](papers/02-charged.md) · [IV](papers/03-schur.md) · [V](papers/05-edge.md) |
| Response, degeneracy and gaps · 响应、简并与能隙 | [VI](papers/04-torus.en.md) · [VII](papers/torus-three.en.md) · [VIII](papers/06-pairing.en.md) · [IX](papers/07-gap.en.md) | [VI](papers/04-torus.md) · [VII](papers/torus-three.md) · [VIII](papers/06-pairing.md) · [IX](papers/07-gap.md) |
| Laughlin states · Laughlin 态 | [X](papers/08-laughlin-oes.en.md) | [X](papers/08-laughlin-oes.md) |
| Jain–Kamilla and hard-core projection · JK 与单幂硬核投影 | [XI](papers/jk-two.en.md) · [XII](papers/jk-higher.en.md) | [XI](papers/jk-two.md) · [XII](papers/jk-higher.md) |

## Papers · 研究稿

[Research roles · 研究分工](AI_CONTRIBUTIONS.md) · [References · 文献与范围](CITATIONS.md) · [Reproduction · 复算与编译](VERIFICATION.md) · [Lean 4](lean/COVERAGE.md)

| Paper | English PDF | 中文 PDF | Online · 在线阅读 | LaTeX |
|---|---|---|---|---|
| I | [Exact local parent Hamiltonians for fully projected two-level Jain states](pdf/01-jain.en.pdf) | [完全投影两层 Jain 态的精确局域母哈密顿量](pdf/01-jain.pdf) | [English](papers/01-jain.en.md) · [中文](papers/01-jain.md) | [EN](papers/01-jain/en.tex) · [中文](papers/01-jain/zh.tex) |
| II | [Three-level Jain parents and their minimum interaction order](pdf/jain-three.en.pdf) | [三层 Jain 母哈密顿量与最小体数](pdf/jain-three.pdf) | [English](papers/jain-three.en.md) · [中文](papers/jain-three.md) | [EN](papers/jain-three/en.tex) · [中文](papers/jain-three/zh.tex) |
| III | [Charged sectors and composite fermions in Jain parent models](pdf/02-charged.en.pdf) | [Jain 母模型的带电激发与复合费米子构型](pdf/02-charged.pdf) | [English](papers/02-charged.en.md) · [中文](papers/02-charged.md) | [EN](papers/02-charged/en.tex) · [中文](papers/02-charged/zh.tex) |
| IV | [The locality cost of exact Landau-level projection](pdf/03-schur.en.pdf) | [完全投影与局域相互作用的代价](pdf/03-schur.pdf) | [English](papers/03-schur.en.md) · [中文](papers/03-schur.md) | [EN](papers/03-schur/en.tex) · [中文](papers/03-schur/zh.tex) |
| V | [Edge zero modes and entanglement ranks of Jain states](pdf/05-edge.en.pdf) | [Jain 态的边缘零模与纠缠秩](pdf/05-edge.pdf) | [English](papers/05-edge.en.md) · [中文](papers/05-edge.md) | [EN](papers/05-edge/en.tex) · [中文](papers/05-edge/zh.tex) |
| VI | [Twist response, pinning and transport on the torus](pdf/04-torus.en.pdf) | [环面上的扭转响应、准空穴钉扎与输运](pdf/04-torus.pdf) | [English](papers/04-torus.en.md) · [中文](papers/04-torus.md) | [EN](papers/04-torus/en.tex) · [中文](papers/04-torus/zh.tex) |
| VII | [Excess zero modes and gapless excitations at 3/7](pdf/torus-three.en.pdf) | [3/7 母模型的额外零模与闭隙](pdf/torus-three.pdf) | [English](papers/torus-three.en.md) · [中文](papers/torus-three.md) | [EN](papers/torus-three/en.tex) · [中文](papers/torus-three/zh.tex) |
| VIII | [Pairing coexistence and bulk energy under a six-body contact](pdf/06-pairing.en.pdf) | [六体接触相互作用下的配对共存与体能量](pdf/06-pairing.pdf) | [English](papers/06-pairing.en.md) · [中文](papers/06-pairing.md) | [EN](papers/06-pairing/en.tex) · [中文](papers/06-pairing/zh.tex) |
| IX | [Gap closure at two endpoints of a six-body Jain family](pdf/07-gap.en.pdf) | [两层 Jain 插值中两个六体端点的闭隙](pdf/07-gap.pdf) | [English](papers/07-gap.en.md) · [中文](papers/07-gap.md) | [EN](papers/07-gap/en.tex) · [中文](papers/07-gap/zh.tex) |
| X | [Orbital entanglement counting and minimum interaction order for Laughlin states](pdf/08-laughlin-oes.en.pdf) | [Laughlin 态的轨道纠缠计数与最低相互作用体数](pdf/08-laughlin-oes.pdf) | [English](papers/08-laughlin-oes.en.md) · [中文](papers/08-laughlin-oes.md) | [EN](papers/08-laughlin-oes/en.tex) · [中文](papers/08-laughlin-oes/zh.tex) |
| XI | [Local Parent Hamiltonians and Composite-Fermion Excitations of Jain–Kamilla and Hard-Core Projected States](pdf/jk-two.en.pdf) | [两层 Jain 态的投影、局域母哈密顿量与复合费米子激发](pdf/jk-two.pdf) | [English](papers/jk-two.en.md) · [中文](papers/jk-two.md) | [EN](papers/jk-two/en.tex) · [中文](papers/jk-two/zh.tex) |
| XII | [Projection Rules and Local Parent Hamiltonians for Higher-Level Jain States](pdf/jk-higher.en.pdf) | [高层 Jain 态的投影与局域母哈密顿量](pdf/jk-higher.pdf) | [English](papers/jk-higher.en.md) · [中文](papers/jk-higher.md) | [EN](papers/jk-higher/en.tex) · [中文](papers/jk-higher/zh.tex) |

## Physical results · 物理结论

Nφ counts flux quanta and Nφ<sup>∗</sup> denotes effective flux. On the sphere Nφ = 2Q. For k particles with total orbital angular momentum J the relative angular momentum is M = kQ − J. A magnetic component is written Jz or Mz. The exponent p is the power of the Jastrow factor. For positive even p, the two-level six-body parameter t takes the values 3, 3+1/p and 4 for JK, full projection and one-factor HC respectively. A value t = 2/3 denotes a coupling. Roman numerals give reading order. File names preserve existing links.

Nφ 是磁通量子数，Nφ<sup>∗</sup> 是有效磁通。球面上 Nφ = 2Q，k 粒子组的总轨道角动量为 J，相对角动量为 M = kQ − J，磁量子数写作 Jz 或 Mz。p 为 Jastrow 实际指数。p 为正偶数时，两层六体参数 t 在 JK、完全投影、单幂 HC 三点依次取 3、3+1/p、4，t = 2/3 表示耦合。罗马数字给出阅读次序，原文件名保留以维持链接。

### I · Exact local parent Hamiltonians for fully projected two-level Jain states · 完全投影两层 Jain 态的精确局域母哈密顿量

For the spherical two-level sequence 2/(2p+1) with integer p ≥ 1, the two- through five-body conditions leave ⌊(N+2)/4⌋ singlets at the closed-shell flux. One six-body direction selects the fully projected Jain state as the unique densest zero mode. On the fermionic sequence use the same rotational scalar on every group of a given size. If a Hamiltonian of order at most five keeps the target as an eigenstate and limsup T<sub>N</sub>/N < 1/2, all these singlets share its energy at large size.

球面两层 2/(2p+1) 序列取整数 p ≥ 1。闭壳磁通下，二至五体条件留下 ⌊(N+2)/4⌋ 个单态。再排斥一个六体方向，完全投影 Jain 态成为唯一最密零模。费米序列上，同体数各组施加相同旋转标量。若至多五体、保持该态为本征态且 limsup T<sub>N</sub>/N < 1/2，则充分大时所有这些单态同能。

[Read · 阅读](papers/01-jain.md) · [English](papers/01-jain.en.md) · [Proofs · 命题与证明](RESULTS.md#a01)

### II · Three-level Jain parents and their minimum interaction order · 三层 Jain 母哈密顿量与最小体数

On sufficiently large spherical closed shells use a common rotational scalar for each group size and a uniform finite relative cutoff. The minimum order is ten at 3/7 and six for the three-level sequence with fixed p ≥ 3. The ten-body lower bound at bosonic 3/4 concerns the specified slice family.

球面充分大的闭壳上，同体数各组取同一旋转标量赝势，截断统一有限。3/7 最少需要十体。固定 p ≥ 3 后，三层序列最少需要六体。玻色 3/4 的十体下界限于指定切片族。

[Read · 阅读](papers/jain-three.md) · [English](papers/jain-three.en.md) · [Proofs · 命题与证明](RESULTS.md#k01)

### III · Charged sectors and composite fermions in Jain parent models · Jain 母模型的带电激发与复合费米子构型

Each added flux quantum at two filled levels produces two holes. JK, full projection and one-factor HC have the same asymptotic counting ratios, yet maximum overlaps of their full quasihole spaces decay exponentially for fixed added flux. The fully projected analysis also treats a single hole, a single quasiparticle, promotion costs and charged sectors at 3/7.

两层闭壳每增加一个磁通产生两个空穴。JK、完全投影和单幂 HC 的计数遵从同一渐近比例，三者完整准空穴空间之间的最大重叠却指数衰减。另给出完全投影的单孔、单准粒子、升层代价和三层 3/7 的带电扇区。

| Sphere · 球面 | Lowest CF branch · 最低分支 | Two-level image · 两层像 | Local kernel · 局域核 |
|---|---:|---:|---:|
| [One hole · 单空穴](papers/02-charged.en.md#singlehole), N = 2n+1, n ≥ 4 | n+2 | 2n+2 | 3n |
| [Two holes · 双空穴](papers/02-charged.en.md#twoholes), N = 2n, n ≥ 8 | C(n+2,2) | C(2n+2,2) | (9n²−11n+8)/2 |

[Read · 阅读](papers/02-charged.md) · [English](papers/02-charged.en.md) · [Proofs · 命题与证明](RESULTS.md#b01)

### IV · The locality cost of exact Landau-level projection · 完全投影与局域相互作用的代价

At 3/7 frustration-free selection of the entire top-level single-hole branch costs order linear in N. Static elimination preserves the ordinary image. The first persistent irreducible width is at order five for 2/5 and six for 3/7.

在 3/7 逐项零能地选出最高层单空穴需要体数随 N 线性增长。静态消元保留普通投影像。首次出现不衰减不可约谱宽的体数在 2/5 为五，在 3/7 为六。

[Read · 阅读](papers/03-schur.md) · [English](papers/03-schur.en.md) · [Proofs · 命题与证明](RESULTS.md#f04)

### V · Edge zero modes and entanglement ranks of Jain states · Jain 态的边缘零模与纠缠秩

At two-level coexistence the disk kernel can exceed the cut rank of the regular state. At 3/7 the low particle and orbital blocks agree for the specified cuts. Their sequences depend on the retained count modulo three.

两层配对共存点的圆盘核可大于普通态的切割秩。三层 3/7 的低阶粒子与轨道块在给定切口范围内等秩，保留人数模 3 决定起始序列。

[Read · 阅读](papers/05-edge.md) · [English](papers/05-edge.en.md) · [Proofs · 命题与证明](RESULTS.md#h03)

### VI · Twist response, pinning and transport on the torus · 环面上的扭转响应、准空穴钉扎与输运

Corrected columnwise projection, full projection and one-factor HC with center-of-mass factors each generate a (2p+1)-dimensional densest torus kernel. Separate results concern pinning, transport and twist response for fully projected parents, and the relation between degeneracy and the mean Chern number at three filled levels.

环面上，修正的逐列投影、完全投影和保留质心因子的单幂 HC 各有 2p+1 维完整最密核。另研究完全投影母模型中的空穴钉扎、移动和扭转响应，以及三层的简并度与平均陈数。

[Read · 阅读](papers/04-torus.md) · [English](papers/04-torus.en.md) · [Proofs · 命题与证明](RESULTS.md#g01)

### VII · Excess zero modes and gapless excitations at 3/7 · 3/7 母模型的额外零模与闭隙

For 3/7 torus shells with N = 3n and n ≥ 4 the three original contact models have 77 zero modes each. At fixed shape and contact strengths the first positive energy is at most C/N² for the ten-body and combined models. At large size a thirteen-body term selects the Jain seven. Its bulk gap is open.

3/7 环面闭壳 N = 3n、n ≥ 4，三个原接触模型各有 77 个零模。固定形状与接触强度，十体及九加十体模型的第一正能量至多 C/N²。充分大时十三体正项可选出 Jain 七维，修正模型的体能隙未定。

[Read · 阅读](papers/torus-three.md) · [English](papers/torus-three.en.md) · [Proofs · 命题与证明](RESULTS.md#n01)

### VIII · Pairing coexistence and bulk energy under a six-body contact · 六体接触相互作用下的配对共存与体能量

At t = 2/3 on spherical closed shells with N = 4k+2 ≥ 10, four- and seven-body contacts select the paired and regular branches respectively. Their local responses remain distinct at large size. An added four-body field gives a cusp. Two lines and a conic exhaust the directions of vanishing bulk energy density.

在 t = 2/3 且 N = 4k+2 ≥ 10 的闭壳球面，四体和七体接触分别留下配对态和普通态。局部信号在大体系中仍可区分。另加四体耦合产生基态能量尖点。六体方向的零能量密度集合由两条直线与一条二次曲线给出。

[Read · 阅读](papers/06-pairing.md) · [English](papers/06-pairing.en.md) · [Proofs · 命题与证明](RESULTS.md#h01)

### IX · Gap closure at two endpoints of a six-body Jain family · 两层 Jain 插值中两个六体端点的闭隙

With fixed contact strengths in magnetic units, the first positive energy is at most C(log N)²/N for H(∞) on a sphere or fixed-shape torus and H(0) on a fixed-shape torus, for all sufficiently large even N. The physical Jain point and three-body Gaffnian gaps remain open.

对固定磁长单位下的接触项，H(∞) 在球面与固定形状环面、H(0) 在固定形状环面的第一正能量至多为 C(log N)²/N。该界适用于充分大的偶数 N。物理 Jain 点与三体 Gaffnian 的能隙仍未确定。

[Read · 阅读](papers/07-gap.md) · [English](papers/07-gap.en.md) · [Proofs · 命题与证明](RESULTS.md#j01)

### X · Orbital entanglement counting and minimum interaction order for Laughlin states · Laughlin 态的轨道纠缠计数与最低相互作用体数

For spherical fermionic Laughlin states at ν = 1/(2r−1), retain 2 ≤ ℓ ≤ N−1 consecutive polar orbitals. Rectangle partitions give every block rank. At ℓ ≥ r(r−1), selecting the Schmidt support across all particle sectors requires order r. For 1/5, pair terms cease to suffice at six orbitals.

球面费米 Laughlin 态 ν = 1/(2r−1)，保留 2 ≤ ℓ ≤ N−1 个连续极区轨道，各块的秩由矩形分拆精确给出。ℓ ≥ r(r−1) 时，在所有粒子数上精确选出 Schmidt 支撑需要 r 体项。在 1/5，从六个轨道起二体条件就不够。

[Read · 阅读](papers/08-laughlin-oes.md) · [English](papers/08-laughlin-oes.en.md) · [Proofs · 命题与证明](RESULTS.md#e01)

### XI · Local Parent Hamiltonians and Composite-Fermion Excitations of Jain–Kamilla and Hard-Core Projected States · 两层 Jain 态的投影、局域母哈密顿量与复合费米子激发

For the positive-field fermionic sequence at ν=2/(2p+1), changing a single six-body direction above common two- through five-body terms selects JK, full projection or one-factor HC. Pairwise overlap amplitudes decay exponentially with size. Keeping a fixed positive overlap with the fully projected state in a JK expansion requires promoting a number of composite fermions proportional to the particle number.

对 ν=2/(2p+1) 的正向费米序列，共用二至五体约束，只改变一个六体方向就能分别选出 JK、完全投影和单幂 HC 态。两两重叠振幅随系统大小指数衰减。用 JK 构型逼近完全投影态并保持固定正重叠，需要同时提升与粒子数同阶的复合费米子。

[Read · 阅读](papers/jk-two.md) · [English](papers/jk-two.en.md) · [Proofs · 命题与证明](RESULTS.md#jk01)

### XII · Projection Rules and Local Parent Hamiltonians for Higher-Level Jain States · 高层 Jain 态的投影与局域母哈密顿量

At 3/7 a common parent permits local selection among three projections. To select JK alone on every sufficiently large closed shell requires order ten for rotationally invariant positive terms on each group at uniform finite cutoffs. At 3/13 order nine suffices along specified arcs. At 4/9 an exponentially large competing family obstructs selection at lower order.

3/7 的三态共同模型可用一条局域方向选态。单独选出 JK 时，在逐组半正定、统一有限截止的旋转标量模型中，覆盖所有充分大闭壳至少需要十体。3/13 的指定路径上至多九体足够。4/9 则有指数多零模阻碍低体选态。

[Read · 阅读](papers/jk-higher.md) · [English](papers/jk-higher.en.md) · [Proofs · 命题与证明](RESULTS.md#jk12)

## Lean 4

**[Lean 4](lean/COVERAGE.md)** · This repository includes complete Lean proofs for **37 of 94 results**. 本仓库列出的 **94 项成果**中，以下 **37 项**有完整的 Lean 证明。

| ID | Result | 结论 | Scope · 适用范围 |
|---|---|---|---|
| [A01](lean/COVERAGE.md#a01) | Unique densest zero mode | 唯一最密零模 | N = 2n ≥ 4, p ≥ 1 |
| [A02](lean/COVERAGE.md#a02) | Full clustering kernel | 聚类约束的完整核 | N = 2n ≥ 4, p ≥ 1 |
| [A03](lean/COVERAGE.md#a03) | Rank of the six-body constraint | 六体条件的秩 | N = 2n ≥ 6, p ≥ 1 |
| [A04](lean/COVERAGE.md#a04) | Selected amplitudes | 指定构型的振幅 | N = 2n ≥ 6, p, q ≥ 1 |
| [A05](lean/COVERAGE.md#a05) | Six-body minimality at fixed cutoff | 固定截断下六体最小性 | p ≥ 1, fixed T, sufficiently large N = 2n |
| [A06](lean/COVERAGE.md#a06) | Minimum equal-kernel list | 等核模型的最少项数 | p ≥ 1, all fluxes. Minimum for N = 2,…,6 at N<sub>φ</sub> ≥ 5p+1 |
| [A07](lean/COVERAGE.md#a07) | Explicit local contact operators | 显式局域接触算符 | p ≥ 1, all fluxes. Spectral example at p = 2, N = 4, N<sub>φ</sub> = 6 |
| [A08](lean/COVERAGE.md#a08) | Singlets squeezed from the Jain root | Jain 根构型下的受挤压单态 | N = 2n ≥ 4, p ≥ 1 |
| [A09](lean/COVERAGE.md#a09) | Rotational averaging at fixed total degree | 固定总次数的旋转平均 | p ≥ 1, N = 2n ≥ 4. Extra flux h for n ≥ 4+5h |
| [A10](lean/COVERAGE.md#a10) | Six-body minimality for growing cutoffs | 增长截断下的六体最小性 | even p ≥ 2, limsup T<sub>N</sub>/N &lt; 1/2 |
| [B01](lean/COVERAGE.md#b01) | Injectivity on two levels | 两层投影的单射性 | p ≥ 1, N<sub>φ</sub><sup>∗</sup> ≥ 0, N ≥ N<sub>φ</sub><sup>∗</sup>+4 |
| [B02](lean/COVERAGE.md#b02) | Inverting the lowest CF branches | 最低 CF 分支的反演 | p ≥ 1, N = 2n, n ≥ 2. +d for 1 ≤ d ≤ n+1, −d for 1 ≤ d ≤ n/3 |
| [B03](lean/COVERAGE.md#b03) | Complete single-hole kernel | 单准空穴的全部零模 | p ≥ 1, N = 2n+1, n ≥ 4, N<sub>φ</sub> = (2p+1)n−1 |
| [B04](lean/COVERAGE.md#b04) | No single-quasiparticle zero mode | 单准粒子扇区无零模 | p ≥ 1, N = 2n+1, n ≥ 2, N<sub>φ</sub> = (2p+1)n−2 |
| [B05](lean/COVERAGE.md#b05) | Two extra exciton branches | 两条额外激子支 | p ≥ 1, N = 2n ≥ 8, N<sub>φ</sub> = p(2n−1)+n−1 |
| [B06](lean/COVERAGE.md#b06) | Exact counts at small sizes | 小尺寸的逐自旋计数 | p ≥ 1, N = 7 at 6p+2 or N = 8 at 7p+3 |
| [B09](lean/COVERAGE.md#b09) | The final singlet for eight electrons and two holes | 八电子双空穴中的最后一个单态 | N = 8, p = 2, N<sub>φ</sub> = 17. Exact finite shell · 固定球面体系 |
| [C01](lean/COVERAGE.md#c01) | Many-hole bound for positive terms | 局域正项的多空穴下界 | p ≥ 1, two holes for n ≥ 4, or fixed hole number |
| [C02](lean/COVERAGE.md#c02) | Degeneracy with signed terms | 允许正负抵消时的简并 | p ≥ 1, fixed cutoffs and one algebraic branch, sufficiently large n |
| [D01](lean/COVERAGE.md#d01) | Static effective operator | 静态有效算符 | p ≥ 1, N<sub>φ</sub> ≥ 1 on the sphere, TK weights at p = 2 |
| [D02](lean/COVERAGE.md#d02) | Exact kernel after elimination | 消元后的精确零模 | p ≥ 1, m = N<sub>φ</sub><sup>∗</sup> ≥ 0. Rank for N ≥ m+4 |
| [D03](lean/COVERAGE.md#d03) | Nonadditivity at infinite separation | 无限远仍有能量差 | N = 5, p ≥ 1, V<sub>p−1</sub> = 1 |
| [D04](lean/COVERAGE.md#d04) | Long-range four- and five-body widths | 四体和五体的长程谱宽 | Plane · 平面, five particles for p ≥ 1, four for p ≥ 3. TK at p = 2, M ≥ 200 |
| [D05](lean/COVERAGE.md#d05) | First persistent spectral width | 首次不衰减的体数 | Plane · 平面, p ≥ 1, M → ∞ at fixed body order |
| [D06](lean/COVERAGE.md#d06) | Even and odd four-body limits | 四体谱宽的两个极限 | Plane · 平面, p ≥ 3, M = 2n or 2n+1, n → ∞ |
| [E01](lean/COVERAGE.md#e01) | Finite orbital counting bound | 有限轨道计数上界 | m ≥ 1, A+B = m(N−1)+1 |
| [E02](lean/COVERAGE.md#e02) | Exact counting at bosonic 1/2 | 玻色 1/2 的等号 | m = 2, A+B = 2(N−1)+1, d ∈ ℤ |
| [E03](lean/COVERAGE.md#e03) | Exact counting at fermionic 1/3 | 费米 1/3 的等号 | m = 3, A+B = 3(N−1)+1, d ∈ ℤ |
| [E04](lean/COVERAGE.md#e04) | Polar orbital ranks at odd Laughlin denominators | 奇分母 Laughlin 态的极区轨道纠缠秩 | m = 2r−1 ≥ 3, 2 ≤ ℓ ≤ N−1 |
| [E05](lean/COVERAGE.md#e05) | Minimum interaction order for the orbital support | 选出轨道纠缠支撑的最低相互作用体数 | m = 2r−1 ≥ 3, 2 ≤ ℓ ≤ N−1 |
| [F05](lean/COVERAGE.md#f05) | Body-order lower bound in an orbital window | 轨道窗内的体数下界 | Even p ≥ 2. Fixed polar window ℓ, sufficiently large sphere, then ℓ → ∞ |
| [H01](lean/COVERAGE.md#h01) | Six-body direction and spherical closed-shell degeneracy | 六体方向与球面闭壳简并 | N = 2n ≥ 6, even p ≥ 2, t ∈ ℂ ∪ {∞} |
| [H03](lean/COVERAGE.md#h03) | Paired contribution to low disk counts | 圆盘低阶零模的配对分支 | Disk · 圆盘, even p ≥ 2, finite t ≠ 0, m &gt; 4j+2+5⌊1+√(1+4j)⌋ |
| [H04](lean/COVERAGE.md#h04) | Four- and seven-body selection | 四体和七体接触选支 | even p ≥ 2, N = 4j+2 ≥ 10, t = 2/3, positive couplings |
| [JK01](lean/COVERAGE.md#jk01) | From JK to one-factor hard-core projection | 从 JK 到单幂硬核投影 | N = 2n ≥ 6, even p ≥ 2. Integer q ≥ 1, then q → ∞ at fixed N |
| [JK02](lean/COVERAGE.md#jk02) | Selecting each point by varying one six-body multiplet | 逐点改变一个六体多重态选出曲线上各态 | N = 2n ≥ 6, even p ≥ 2, 3 ≤ t ≤ 4, positive penalties |
| [JK04](lean/COVERAGE.md#jk04) | Minimum number of directions preserving every zero mode | 保持全部零模的最少赝势方向 | Even p ≥ 2, 3 ≤ t ≤ 4, all fluxes and particle numbers · 全磁通与全粒子数 |

Manuscripts and proofs are research material. ChatGPT assisted with derivation and writing. [Roles and limits](AI_CONTRIBUTIONS.md) · [核验边界](VERIFICATION.md#scope-of-checks)
