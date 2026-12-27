# FQHE Research · 分数量子霍尔研究

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

[English guide](pdf/overview-en.pdf) · [中文导读](pdf/overview-zh.pdf) · [Collected papers](pdf/FQHE-en.pdf) · [中文合订本](pdf/FQHE-zh.pdf) · [Results by ID · 按编号查证明](RESULTS.md)

## Overview

An exact local parent Hamiltonian for **fully projected two-level Jain states** in the lowest Landau level selects a unique densest zero mode on the sphere. The construction covers the positive Jain sequence **ν = 2/(2p+1)** at nonnegative effective flux. Even p gives fermions (2/5, 2/9, …) and odd p gives bosons (2/3, 2/7, …). At 2/5 a single six-electron condition at relative angular momentum 33 resolves the degeneracy left by the lower-body terms.

Increasing the flux exposes extra zero modes. We count their composite-fermion content, identify what local interactions can select after projection and compute transport for pinned holes. Entanglement cuts distinguish the edge count of a chosen state from the full edge space of its Hamiltonian. The gap bounds refer to two deformed six-body endpoints. **The bulk gap at the physical Jain coupling remains open.**

## 研究概述

在最低朗道能级内，我们构造了**完全投影的两层 Jain 态的精确局域母哈密顿量**。球面上它给出唯一最密零模，覆盖非负有效磁通下整个正向序列 **ν = 2/(2p+1)**。偶数 p 给费米子（2/5、2/9 等），奇数 p 给玻色子（2/3、2/7 等）。在 2/5，相对角动量 33 下的一个六电子条件恰好解除低体项留下的简并。

增加磁通会产生额外零模。我们给出它们的复合费米子构型，研究完全投影后局域相互作用能选出哪些态，并计算钉扎空穴的电荷输运。在同一模型里，切割一个球面态得到的纠缠秩可以小于圆盘边缘零模数。闭隙上界适用于形变后的两个六体端点。**物理 Jain 点的体能隙仍未确定。**

## Papers · 研究稿

[Research roles · 研究分工](AI_CONTRIBUTIONS.md) · [References · 文献与范围](CITATIONS.md) · [Reproduction · 复算与编译](VERIFICATION.md) · [Lean 4](lean/COVERAGE.md)

| Paper | English PDF | 中文 PDF | Online · 在线阅读 | LaTeX |
|---|---|---|---|---|
| I | [Exact local parent Hamiltonians for fully projected two-level Jain states](pdf/01-jain.en.pdf) | [完全投影两层 Jain 态的精确局域母哈密顿量](pdf/01-jain.pdf) | [English](papers/01-jain.en.md) · [中文](papers/01-jain.md) | [EN](papers/01-jain/en.tex) · [中文](papers/01-jain/zh.tex) |
| II | [The origin of excess quasihole zero modes in projected Jain parent Hamiltonians](pdf/02-charged.en.pdf) | [完全投影 Jain 母模型中额外准空穴零模的起源](pdf/02-charged.pdf) | [English](papers/02-charged.en.md) · [中文](papers/02-charged.md) | [EN](papers/02-charged/en.tex) · [中文](papers/02-charged/zh.tex) |
| III | [The cost of locality in selecting projected quasiholes](pdf/03-schur.en.pdf) | [完全投影与准空穴选态的局域性代价](pdf/03-schur.pdf) | [English](papers/03-schur.en.md) · [中文](papers/03-schur.md) | [EN](papers/03-schur/en.tex) · [中文](papers/03-schur/zh.tex) |
| IV | [Fractional charge and exchange of fully projected Jain quasiholes on a torus](pdf/04-torus.en.pdf) | [环面上完全投影 Jain 准空穴的分数电荷与交换](pdf/04-torus.pdf) | [English](papers/04-torus.en.md) · [中文](papers/04-torus.md) | [EN](papers/04-torus/en.tex) · [中文](papers/04-torus/zh.tex) |
| V | [Entanglement ranks and disk edge zero modes of projected Jain states](pdf/05-edge.en.pdf) | [完全投影 Jain 态的纠缠秩与圆盘边缘零模](pdf/05-edge.pdf) | [English](papers/05-edge.en.md) · [中文](papers/05-edge.md) | [EN](papers/05-edge/en.tex) · [中文](papers/05-edge/zh.tex) |
| VI | [Pairing coexistence and bulk energy under a six-body contact](pdf/06-pairing.en.pdf) | [六体接触相互作用下的配对共存与体能量](pdf/06-pairing.pdf) | [English](papers/06-pairing.en.md) · [中文](papers/06-pairing.md) | [EN](papers/06-pairing/en.tex) · [中文](papers/06-pairing/zh.tex) |
| VII | [Gap closure at two endpoints of a six-body Jain family](pdf/07-gap.en.pdf) | [两层 Jain 插值中两个六体端点的闭隙](pdf/07-gap.pdf) | [English](papers/07-gap.en.md) · [中文](papers/07-gap.md) | [EN](papers/07-gap/en.tex) · [中文](papers/07-gap/zh.tex) |
| VIII | [Orbital entanglement counting and minimum interaction order for Laughlin states](pdf/08-laughlin-oes.en.pdf) | [Laughlin 态的轨道纠缠计数与最低相互作用体数](pdf/08-laughlin-oes.pdf) | [English](papers/08-laughlin-oes.en.md) · [中文](papers/08-laughlin-oes.md) | [EN](papers/08-laughlin-oes/en.tex) · [中文](papers/08-laughlin-oes/zh.tex) |

## Physical results · 物理结论

In Papers IV–VII, p is even and D = 2p+1. The parameter t changes a six-electron interaction. The Jain value is t = 3+1/p. The value t = 2/3 labels a coupling.

第四至七篇固定正偶数 p，D = 2p+1。参数 t 控制六体相互作用，Jain 点为 t = 3+1/p。文中的 t = 2/3 是耦合参数，与填充率分开记。

### I · Local parent Hamiltonian for fully projected Jain states · 完全投影 Jain 态的局域母哈密顿量

At the closed-shell flux on a sphere, two- through five-body constraints leave ⌊(N+2)/4⌋ singlets. Excluding one more six-body direction selects the fully projected Jain state as the unique densest zero mode. On the fermionic sequence even signed lower orders with growing cutoff limsup T<sub>N</sub>/N < 1/2 cannot isolate that state.

球面上，二至五体条件在闭壳磁通留下 ⌊(N+2)/4⌋ 个单态。再排斥一个六体方向，完全投影 Jain 态成为唯一最密零模。费米序列上，即使允许二至五体赝势有正负号、截断随 N 增长且 limsup T<sub>N</sub>/N < 1/2，仍无法单独选出它。

[Read · 阅读](papers/01-jain.md) · [English](papers/01-jain.en.md) · [Proofs · 命题与证明](RESULTS.md#a01)

### II · Composite fermions in the extra quasihole zero modes · 额外准空穴零模的复合费米子构型

For fixed h holes on a sphere the lowest branch, two-level projected image and full local kernel approach the dimension ratio 1 ∶ 2<sup>h</sup> ∶ 3<sup>h</sup>. Full coverage eventually requires exactly h promotions beyond the two levels. A free torus hole also has a third branch. Promotion to Λ₂ alone fails at generic shape.

固定 h 个球面空穴，最低分支、两层投影像和完整局域核的维数之比趋于 1 ∶ 2<sup>h</sup> ∶ 3<sup>h</sup>。要张满核，充分大时恰需允许 h 人升出前两层。环面自由单空穴也有第三支，一般形状下只升到 Λ₂ 不够。

| Sphere · 球面 | Lowest CF branch · 最低分支 | Two-level image · 两层像 | Local kernel · 局域核 |
|---|---:|---:|---:|
| [One hole · 单空穴](papers/02-charged.en.md#singlehole), N = 2n+1, n ≥ 4 | n+2 | 2n+2 | 3n |
| [Two holes · 双空穴](papers/02-charged.md#eightcf), N = 8, p = 2 | 15 | 45 | 60 |
| [Two holes · 双空穴](papers/02-charged.en.md#twoholes), N = 2n, n ≥ 8 | C(n+2,2) | C(2n+2,2) | (9n²−11n+8)/2 |

[Read · 阅读](papers/02-charged.md) · [English](papers/02-charged.en.md) · [Proofs · 命题与证明](RESULTS.md#b01)

### III · Locality and the cost of selecting a projected space · 完全投影后的局域性与选态代价

Keep k ≥ 3 particles in a spherical closed shell with N ≥ 2(p+1)k+4. Full projection raises the minimum order of positive terms selecting the particle support from two to k. Static Schur elimination recovers the projected kernel but can retain an energy difference between arbitrarily distant clusters.

在球面闭壳上保留 k ≥ 3 人且 N ≥ 2(p+1)k+4，用正项精确选出粒子支撑所需的最低体数由投影前的二升至投影后的 k。静态 Schur 补能精确保留投影后的零模空间，但分离的粒子团之间仍有不消失的能量差。

[Read · 阅读](papers/03-schur.md) · [English](papers/03-schur.en.md) · [Proofs · 命题与证明](RESULTS.md#f04)

### IV · Torus pinning, charge transport and exchange · 环面上的钉扎、电荷泵与交换

At 2/5, resolving the levels of two pinned holes leaves 20, 10 and 5 zero modes successively. The equal-weight, twist-averaged pump has magnitude e/5 in all three spaces. Full pins also allow control at fixed twist for arbitrary initial states. Exchange is evaluated on a specified path with the adiabatic limit taken at each size first.

在 2/5，两个异位空穴的钉扎依次留下 20、10、5 个零模。这三个空间等权取态并对扭转平均后，泵送电荷大小都是 e/5。对全钉扎还可控制固定扭转下的任意初态。交换矩阵只对指定路径求得，先在每个尺寸取绝热极限。

[Read · 阅读](papers/04-torus.md) · [English](papers/04-torus.en.md) · [Proofs · 命题与证明](RESULTS.md#g01)

### V · Disk edges and three entanglement cuts · 圆盘边缘与三种纠缠切割

At the Jain coupling the low disk counts match particle, polar-cap and orbital ranks of the regular state when both sides are large and the orbital cut is suitably placed. At t = 2/3 and even retained particle number, a paired branch increases the disk count by half without increasing the regular state's ranks.

在 Jain 点，低阶圆盘零模数等于普通态的粒子、球冠和轨道纠缠秩，要求两侧足够大且轨道切口靠近匹配位置。在 t = 2/3 并保留偶数人时，配对分支让圆盘计数增加一半，普通态的切割秩没有增加。

[Read · 阅读](papers/05-edge.md) · [English](papers/05-edge.en.md) · [Proofs · 命题与证明](RESULTS.md#h03)

### VI · Pairing coexistence and bulk energy density · 配对共存和体能量密度

At t = 2/3 on spherical closed shells with N = 4k+2 ≥ 10, four- and seven-body contacts select the paired and regular branches respectively. Their local responses remain distinct at large size. An added four-body field gives a cusp. Two lines and a conic exhaust the directions of vanishing bulk energy density.

在 t = 2/3 且 N = 4k+2 ≥ 10 的闭壳球面，四体和七体接触分别留下配对态和普通态。局部信号在大体系中仍可区分。另加四体耦合产生基态能量尖点。六体方向的零能量密度集合由两条直线与一条二次曲线给出。

[Read · 阅读](papers/06-pairing.md) · [English](papers/06-pairing.en.md) · [Proofs · 命题与证明](RESULTS.md#h01)

### VII · First positive energy at two six-body endpoints · 两个六体端点的第一正能量

With fixed contact strengths in magnetic units, the first positive energy is at most C(log N)²/N for H(∞) on a sphere or fixed-shape torus and H(0) on a fixed-shape torus, for all sufficiently large even N. The physical Jain point and three-body Gaffnian gaps remain open.

对固定磁长单位下的接触项，H(∞) 在球面与固定形状环面、H(0) 在固定形状环面的第一正能量至多为 C(log N)²/N。该界适用于充分大的偶数 N。物理 Jain 点与三体 Gaffnian 的能隙仍未确定。

[Read · 阅读](papers/07-gap.md) · [English](papers/07-gap.en.md) · [Proofs · 命题与证明](RESULTS.md#j01)

### VIII · Orbital counting and minimum body order for Laughlin states · Laughlin 态的轨道纠缠计数和最低体数

For spherical fermionic Laughlin states at ν = 1/(2r−1), retain 2 ≤ ℓ ≤ N−1 consecutive polar orbitals. Rectangle partitions give every block rank. At ℓ ≥ r(r−1), selecting the Schmidt support across all particle sectors requires order r. For 1/5, pair terms cease to suffice at six orbitals.

球面费米 Laughlin 态 ν = 1/(2r−1)，保留 2 ≤ ℓ ≤ N−1 个连续极区轨道，各块的秩由矩形分拆精确给出。ℓ ≥ r(r−1) 时，在所有粒子数上精确选出 Schmidt 支撑需要 r 体项。在 1/5，从六个轨道起二体条件就不够。

[Read · 阅读](papers/08-laughlin-oes.md) · [English](papers/08-laughlin-oes.en.md) · [Proofs · 命题与证明](RESULTS.md#e01)

## Lean 4

**[Lean 4](lean/COVERAGE.md)** · This repository includes complete Lean proofs for **5 of 54 results**. 本仓库列出的 **54 项成果**中，以下 **5 项**已公开完整的 Lean 证明。

| ID | Result | 结论 | Integer parameters · 整数参数范围 |
|---|---|---|---|
| [A01](lean/COVERAGE.md#a01) | Unique densest zero mode | 唯一最密零模 | N = 2n ≥ 4, p ≥ 1 |
| [A02](lean/COVERAGE.md#a02) | Full clustering kernel | 聚类约束的完整核 | N = 2n ≥ 4, p ≥ 1 |
| [A03](lean/COVERAGE.md#a03) | Rank of the six-body constraint | 六体条件的秩 | N = 2n ≥ 6, p ≥ 1 |
| [A04](lean/COVERAGE.md#a04) | Selected amplitudes | 指定构型的振幅 | N = 2n ≥ 6, p, q ≥ 1 |
| [B01](lean/COVERAGE.md#b01) | Injectivity on two levels | 两层投影的单射性 | p ≥ 1, N<sub>φ</sub><sup>∗</sup> ≥ 0, N ≥ N<sub>φ</sub><sup>∗</sup>+4 |

Manuscripts and proofs are research material. ChatGPT assisted with derivation and writing. [Roles and limits](AI_CONTRIBUTIONS.md) · [核验边界](VERIFICATION.md#scope-of-checks)
