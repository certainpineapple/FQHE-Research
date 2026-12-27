# FQHE Research · 分数量子霍尔研究

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

[English guide](pdf/overview-en.pdf) · [中文导读](pdf/overview-zh.pdf) · [Collected papers](pdf/FQHE-en.pdf) · [中文合订本](pdf/FQHE-zh.pdf) · [Results by ID · 按编号查证明](RESULTS.md)

**10 bilingual papers · 76 results · [Lean 4 proofs for 15 results](lean/COVERAGE.md)**

**中英双语研究稿 10 篇 · 共 76 项结论 · [其中 15 项有完整 Lean 证明](lean/COVERAGE.md)**

## Overview

**Exact local parent Hamiltonians for fully projected Jain states.** On the sphere the [two-level sequence](RESULTS.md#a01) at **ν = 2/(2p+1)**, including **2/5**, has a unique densest zero mode for every integer p ≥ 1. Six-body interactions suffice and are minimal. For the [three-level sequence](RESULTS.md#k01) at **ν = 3/(3p+1)** the minimum is ten at **3/7** and six for **p ≥ 3**. These minima apply on sufficiently large closed shells with a uniform finite relative angular momentum cutoff and the same rotational scalar on every group of a given size. At [bosonic 3/4](RESULTS.md#k04) the lower bound concerns the specified determinant family only.

**Degeneracy and gap bounds on the 3/7 torus.** For N = 3n with n ≥ 4, [three contact Hamiltonians](RESULTS.md#n01) each have **77 zero modes**. The seven Jain states and the full kernel have the same mean Chern response. A [local three-electron measurement](RESULTS.md#n02) distinguishes the seven from their orthogonal complement. At fixed shape, magnetic length and coupling strengths, the [first positive energy](RESULTS.md#n03) above all 77 modes is at most **C/N²** for the ten-body and combined nine- and ten-body models. An [added thirteen-body channel](RESULTS.md#n05) selects the seven at fixed shape on sufficiently large shells. The gap of that modified model and the gap at the physical two-level Jain point remain open.

## 研究概述

**完全投影 Jain 态的精确局域母哈密顿量。** 在球面上，[两层序列](RESULTS.md#a01) **ν = 2/(2p+1)** 对每个正整数 p 都有唯一最密零模，包含 **2/5**。选出该态所需的最小体数是六。[三层序列](RESULTS.md#k01) **ν = 3/(3p+1)** 在 **3/7** 需要十体，**p ≥ 3** 时降至六体。这些最小体数结论适用于充分大的闭壳，要求相对角动量截断统一有限，同一体数的各组施加相同的旋转标量相互作用。[玻色 3/4](RESULTS.md#k04) 的必要性结论限于指定的行列式切片族。

**3/7 环面上的简并与能隙。** 取 N = 3n、n ≥ 4，[三种接触模型](RESULTS.md#n01)各有 **77 个零模**。其中的 Jain 七维与完整核有相同的平均陈响应。[局域三电子测量](RESULTS.md#n02)可区分这七维与其在核内的正交补。固定环面形状、磁长和耦合强度，十体模型及九加十体模型在全部 77 个零模以上的[第一正能量](RESULTS.md#n03)至多为 **C/N²**。固定形状下，[加入十三体通道](RESULTS.md#n05)可在充分大的闭壳上选出 Jain 七维。修正模型的能隙和两层物理 Jain 点的能隙均未确定。

[Derivations · 技术附录](supplement/README.md) · [Finite checks · 有限矩阵复算](supplement/CHECKS.md) · [Internal review and scope · 交叉审查及适用范围](supplement/REVIEW.md)

| Physics · 物理主题 | English | 中文 |
|---|---|---|
| Exact parents and minimum interaction order · 母哈密顿量与最小体数 | [I](papers/01-jain.en.md) · [II](papers/jain-three.en.md) | [I](papers/01-jain.md) · [II](papers/jain-three.md) |
| Charged sectors, locality and entanglement · 激发、局域性与纠缠 | [III](papers/02-charged.en.md) · [IV](papers/03-schur.en.md) · [V](papers/05-edge.en.md) | [III](papers/02-charged.md) · [IV](papers/03-schur.md) · [V](papers/05-edge.md) |
| Response, degeneracy and gaps · 响应、简并与能隙 | [VI](papers/04-torus.en.md) · [VII](papers/torus-three.en.md) · [VIII](papers/06-pairing.en.md) · [IX](papers/07-gap.en.md) | [VI](papers/04-torus.md) · [VII](papers/torus-three.md) · [VIII](papers/06-pairing.md) · [IX](papers/07-gap.md) |
| Laughlin states · Laughlin 态 | [X](papers/08-laughlin-oes.en.md) | [X](papers/08-laughlin-oes.md) |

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

## Physical results · 物理结论

Nφ counts flux quanta and Nφ<sup>∗</sup> denotes effective flux. On the sphere Nφ = 2Q. For k particles with total orbital angular momentum J the relative angular momentum is M = kQ − J. A magnetic component is written Jz or Mz. The exponent p is the power of the Jastrow factor. The two-level six-body coupling t has Jain value 3+1/p. A value t = 2/3 denotes a coupling. Roman numerals give reading order. File names preserve existing links.

Nφ 是磁通量子数，Nφ<sup>∗</sup> 是有效磁通。球面上 Nφ = 2Q，k 粒子组的总轨道角动量为 J，相对角动量为 M = kQ − J，磁量子数写作 Jz 或 Mz。p 为 Jastrow 实际指数。两层六体参数 t 在 Jain 点取 3+1/p，t = 2/3 表示耦合。罗马数字给出阅读次序，原文件名保留以维持链接。

### I · Exact local parent Hamiltonians for fully projected two-level Jain states · 完全投影两层 Jain 态的精确局域母哈密顿量

For the spherical two-level sequence 2/(2p+1) with integer p ≥ 1, the two- through five-body conditions leave ⌊(N+2)/4⌋ singlets at the closed-shell flux. One six-body direction selects the fully projected Jain state as the unique densest zero mode. On the fermionic sequence use the same rotational scalar on every group of a given size. If a Hamiltonian of order at most five keeps the target as an eigenstate and limsup T<sub>N</sub>/N < 1/2, all these singlets share its energy at large size.

球面两层 2/(2p+1) 序列取整数 p ≥ 1。闭壳磁通下，二至五体条件留下 ⌊(N+2)/4⌋ 个单态。再排斥一个六体方向，完全投影 Jain 态成为唯一最密零模。费米序列上，同体数各组施加相同旋转标量。若至多五体、保持该态为本征态且 limsup T<sub>N</sub>/N < 1/2，则充分大时所有这些单态同能。

[Read · 阅读](papers/01-jain.md) · [English](papers/01-jain.en.md) · [Proofs · 命题与证明](RESULTS.md#a01)

### II · Three-level Jain parents and their minimum interaction order · 三层 Jain 母哈密顿量与最小体数

On sufficiently large spherical closed shells use a common rotational scalar for each group size and a uniform finite relative cutoff. The minimum order is ten at 3/7 and six for the three-level sequence with fixed p ≥ 3. The ten-body lower bound at bosonic 3/4 concerns the specified slice family.

球面充分大的闭壳上，同体数各组取同一旋转标量赝势，截断统一有限。3/7 最少需要十体。固定 p ≥ 3 后，三层序列最少需要六体。玻色 3/4 的十体下界限于指定切片族。

[Read · 阅读](papers/jain-three.md) · [English](papers/jain-three.en.md) · [Proofs · 命题与证明](RESULTS.md#k01)

### III · Charged sectors and composite fermions in Jain parent models · Jain 母模型的带电激发与复合费米子构型

For fixed h on a sphere the lowest branch, ordinary image and local kernel approach 1 ∶ 2ʰ ∶ 3ʰ at two levels and 1 ∶ 3ʰ ∶ 4ʰ at 3/7. At 2/5 the promotion count and highest required level differ.

球面固定 h 个空穴，最低分支、普通投影像、局域零模的维数比在两层趋于 1 ∶ 2ʰ ∶ 3ʰ，在三层 3/7 趋于 1 ∶ 3ʰ ∶ 4ʰ。2/5 双空穴要区分升层人数和最高层号。

| Sphere · 球面 | Lowest CF branch · 最低分支 | Two-level image · 两层像 | Local kernel · 局域核 |
|---|---:|---:|---:|
| [One hole · 单空穴](papers/02-charged.en.md#singlehole), N = 2n+1, n ≥ 4 | n+2 | 2n+2 | 3n |
| [Two holes · 双空穴](papers/02-charged.md#eightcf), N = 8, p = 2 | 15 | 45 | 60 |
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

Full pinning at 2/5 gives an adiabatic twist-averaged pump of e/5. At 3/7 the rank-seven and rank-77 spaces have equal average twist response. The seven-dimensional pinned top-level hole branch has geometric ratio 1/7. A separate e/7 pump would require isolation of that bundle.

2/5 全钉扎的绝热扭转平均泵送为 e/5。3/7 的七维和 77 维平均扭转响应相同。钉扎单空穴时，最高层七维分支的几何比值为 1/7。把它解释成独立的 e/7 泵还需要隔离该丛。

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

## Lean 4

**[Lean 4](lean/COVERAGE.md)** · This repository includes complete Lean proofs for **15 of 76 results**. 本仓库列出的 **76 项成果**中，以下 **15 项**已公开完整的 Lean 证明。

| ID | Result | 结论 | Scope · 适用范围 |
|---|---|---|---|
| [A01](lean/COVERAGE.md#a01) | Unique densest zero mode | 唯一最密零模 | N = 2n ≥ 4, p ≥ 1 |
| [A02](lean/COVERAGE.md#a02) | Full clustering kernel | 聚类约束的完整核 | N = 2n ≥ 4, p ≥ 1 |
| [A03](lean/COVERAGE.md#a03) | Rank of the six-body constraint | 六体条件的秩 | N = 2n ≥ 6, p ≥ 1 |
| [A04](lean/COVERAGE.md#a04) | Selected amplitudes | 指定构型的振幅 | N = 2n ≥ 6, p, q ≥ 1 |
| [A05](lean/COVERAGE.md#a05) | Six-body minimality at fixed cutoff | 固定截断下六体最小性 | p ≥ 1, fixed T, sufficiently large N = 2n |
| [A06](lean/COVERAGE.md#a06) | Minimum equal-kernel list | 等核模型的最少项数 | p ≥ 1, all fluxes. Minimum for N = 2,…,6 at N<sub>φ</sub> ≥ 5p+1 |
| [A08](lean/COVERAGE.md#a08) | Singlets squeezed from the Jain root | Jain 根构型下的受挤压单态 | N = 2n ≥ 4, p ≥ 1 |
| [A10](lean/COVERAGE.md#a10) | Six-body minimality for growing cutoffs | 增长截断下的六体最小性 | even p ≥ 2, limsup T<sub>N</sub>/N &lt; 1/2 |
| [B01](lean/COVERAGE.md#b01) | Injectivity on two levels | 两层投影的单射性 | p ≥ 1, N<sub>φ</sub><sup>∗</sup> ≥ 0, N ≥ N<sub>φ</sub><sup>∗</sup>+4 |
| [B02](lean/COVERAGE.md#b02) | Inverting the lowest CF branches | 最低 CF 分支的反演 | p ≥ 1, N = 2n, n ≥ 2. +d for 1 ≤ d ≤ n+1, −d for 1 ≤ d ≤ n/3 |
| [B04](lean/COVERAGE.md#b04) | No single-quasiparticle zero mode | 单准粒子扇区无零模 | p ≥ 1, N = 2n+1, n ≥ 2, N<sub>φ</sub> = (2p+1)n−2 |
| [D01](lean/COVERAGE.md#d01) | Static effective operator | 静态有效算符 | p ≥ 1, N<sub>φ</sub> ≥ 1 on the sphere, TK weights at p = 2 |
| [E01](lean/COVERAGE.md#e01) | Finite orbital counting bound | 有限轨道计数上界 | m ≥ 1, A+B = m(N−1)+1 |
| [E04](lean/COVERAGE.md#e04) | Polar orbital ranks at odd Laughlin denominators | 奇分母 Laughlin 态的极区轨道纠缠秩 | m = 2r−1 ≥ 3, 2 ≤ ℓ ≤ N−1 |
| [H01](lean/COVERAGE.md#h01) | Six-body direction and spherical closed-shell degeneracy | 六体方向与球面闭壳简并 | N = 2n ≥ 6, even p ≥ 2, t ∈ ℂ ∪ {∞} |

Manuscripts and proofs are research material. ChatGPT assisted with derivation and writing. [Roles and limits](AI_CONTRIBUTIONS.md) · [核验边界](VERIFICATION.md#scope-of-checks)
