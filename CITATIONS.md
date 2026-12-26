# 文献与结论范围 · Sources and scope

[Overview](README.md) · [核验记录](VERIFICATION.md)

## I　两层序列

- [Regnault、Bernevig 与 Haldane，第 4 页](https://arxiv.org/pdf/0901.2121#page=4) 给出 Jain 根构型下受挤压单态空间的维数猜想。A02 直接计算的是聚类条件定义的核。这里没有以两个维数表达式相同代替空间等价的证明。
- [Chen 与 Yang，表 I](https://arxiv.org/pdf/2006.15814#page=7) 已给出费米 2/5 态的消失阶序列。A01 的附加信息是首个允许六体通道内的方向。
- [Sreejith 等，第 2 页](https://arxiv.org/pdf/1809.06325#page=2) 在玻色 2/3 模型中研究过同一相对角动量内的四体线性组合。A01 给出对整个非负有效磁通的两层序列适用的六体构造。
- [A05](papers/01-jain.md#minimality) 将第二篇 [B01 的投影反演](papers/02-charged.md#injection)、[C01 的闭壳切片](papers/02-charged.md#support)和 [C02 的同磁通检测](papers/02-charged.md#locality)推广到正整数 p。五体局部空间的显式生成元使这套检测能作用到 A02 的整个核。对固定 p 和固定有限的相对角动量截断，旋转不变的二至五体项在充分大的闭壳上不能唯一选出目标态。允许逐尺寸选取系数，无需 C02 跨磁通延拓使用的代数分支条件。随尺寸增长的截断、任意无限尾和小尺寸的最优阈值仍未解决。
- [Read 的配对限制](https://arxiv.org/pdf/cond-mat/0601678#page=4) 和 [Ardonne、Kedem 与 Stone 的分组方法](https://arxiv.org/pdf/cond-mat/0409369#page=22) 提供聚类空间过滤的背景。[多体赝势的重数](https://arxiv.org/pdf/cond-mat/0701260#page=3) 解释了固定相对角动量后仍可选择方向的原因。

- [A06](papers/01-jain.md#reduction) 对三至五体逐级限制后只保留每阶一个多重态，另保留六体方向和原二体项。[A07](papers/01-jain.md#contact) 的球面积分逐项还原这个精简模型。若要还原原模型的所有低通道，须对各最高权重数空间的正交基求和。共同截断 T 低于 15p+3 时，所有高体数项也都湮灭 A02 的竞争空间。
- [逐级复核与导数表](VERIFICATION.md#contact-checks) 记录球面归一化、有限尺寸复算与四项下界的适用条件。

## II　带电扇区

- [未投影 Jain 序列](https://arxiv.org/abs/1910.07725) 涉及多个电子朗道能级。第二篇的电子态只在 LLL 内。
- [Junwei He 关于完全投影 2/5 态的二体和三体限制](https://github.com/OpenRSI-Foundation/physics-commons/issues/716) 是闭壳低体数问题。C01、C02 关注跨磁通使用局域规则时带电扇区的简并性。二者的假设和所求结论不同。
- B03、B04 使用 I 的具体母模型。C01 使用 II 的固定局域正项定义。C02 有额外的跨尺寸假设。B04 只需三至五体的次数下界。C02 允许抵消，正交性推论需要厄米性或正规性。计数不确定正能激发的能谱顺序。

## III　静态消元

- [Chen、Bandyopadhyay 与 Seidel](https://arxiv.org/pdf/1702.00706#page=13) 给出输入的球面相互作用和轨道约定。静态 Schur 补的零模恒等式是一般的有限维正半定分块矩阵事实。将商空间识别为物理的最低两层 CF 态时要求有效磁通非负。单空穴 2n+2 的计数从 n = 2 起，与 B03 比较时取 n ≥ 4。
- [能量依赖的 Feshbach–Schur 映射](https://arxiv.org/pdf/2105.02058#page=5) 用于区分零能消元和正能本征值问题。D03、D04 只对文中指定的裸静态消元给出非局域性结论。

The papers distinguish the projected and unprojected models, an exact zero-mode count and a rank lower bound, and a fixed-particle separation limit and a thermodynamic gap. No priority claim is made by this index.
## IV　Laughlin 轨道纠缠谱

- [Hermanns、Chandran、Regnault 与 Bernevig，式 (1)、(2)](https://arxiv.org/pdf/1009.4199#page=2) 提出有限尺寸计数猜想。本文对所有正整数 m 给出上界，证明 m = 2、3 时每个单次切割的各分块均取等号。
- [Chandran 等](https://arxiv.org/pdf/1102.2218#page=9) 在完整单元数和越界距离满足条件时比较轨道与粒子切割。[Gangl、Gutiérrez、Szwej，推论 5.1](https://arxiv.org/pdf/2507.06220v3#page=14) 证明粒子切割的饱和。轨道切割同时限制行与列，需另证所得子矩阵的秩。
- [Matsumoto，式 (2.5)](https://arxiv.org/pdf/math/0608751#page=3) 给出有限变量范数所用的 Macdonald 公式。[Nazarov 与 Sklyanin](https://arxiv.org/pdf/1212.2781#page=6) 给出 Sekiguchi–Debiard 算符与特征值。Jack 多项式约定另见 Macdonald, *Symmetric Functions and Hall Polynomials*, 第二版，第六章第 10 节。
- [Bai、Gorsky、Kivinen，引理 3.3 与推论 3.4](https://arxiv.org/pdf/1805.01593#page=7) 给出自由系数的乘法核。第四篇引理 7 通过形式坐标变换与[完备化的平坦性](https://stacks.math.columbia.edu/tag/00MB) 处理首一约束。

## English source notes

- **I.** [Regnault, Bernevig and Haldane](https://arxiv.org/pdf/0901.2121#page=4) conjecture a dimension for singlets squeezed from the Jain root. A02 computes a clustering kernel. Equal dimensions alone would not identify these spaces. [Chen and Yang](https://arxiv.org/pdf/2006.15814#page=7) tabulate the fermionic 2/5 vanishing orders. A01 further selects a direction within the first allowed six-body channel. [Sreejith et al.](https://arxiv.org/pdf/1809.06325#page=2) studied a four-body combination at bosonic 2/3.
- **[A05](papers/01-jain.en.md#minimality)** extends the [projection argument in B01](papers/02-charged.en.md#injection), [closed-shell slices in C01](papers/02-charged.en.md#support) and [single-flux tests in C02](papers/02-charged.en.md#locality) to positive integer p. Explicit generators of the five-particle local space extend the test to the full kernel of A02. For each fixed p and finite relative angular momentum cutoff, rotationally invariant interactions of order at most five cannot isolate the target on sufficiently large shells. The coefficients may change independently at every size, without the algebraic continuation needed for the cross-flux part of C02. Growing cutoffs, arbitrary infinite tails and optimal size thresholds remain outside this result.
- **Methods.** [Read](https://arxiv.org/pdf/cond-mat/0601678#page=4) and [Ardonne, Kedem and Stone](https://arxiv.org/pdf/cond-mat/0409369#page=22) provide background on clustering filtrations. [Simon, Rezayi and Cooper](https://arxiv.org/pdf/cond-mat/0701260#page=3) explain multiplicity within a many-body pseudopotential channel.
- **[A06](papers/01-jain.en.md#reduction) and [A07](papers/01-jain.en.md#contact).** The selected multiplets share the full positive model’s kernel. Contact integrals reproduce the reduced operator exactly. Recovering every excluded lower channel instead requires a sum over its highest-weight multiplicities. At a common cutoff below 15p+3 even higher body orders vanish on the A02 space.
- **II.** The [unprojected Jain sequence](https://arxiv.org/abs/1910.07725) involves multiple electronic Landau levels. [Junwei He’s discussion](https://github.com/OpenRSI-Foundation/physics-commons/issues/716) concerns low-body interactions at closure. C01 and C02 study degeneracy across fluxes in a single electronic Landau level under different hypotheses. B03 and B04 specialize to the interaction of I.
- **III.** [Chen, Bandyopadhyay and Seidel](https://arxiv.org/pdf/1702.00706#page=13) supply the spherical input model and conventions. D02 uses the kernel identity for a positive block matrix. Compare the [energy-dependent Feshbach–Schur map](https://arxiv.org/pdf/2105.02058#page=5) for spectral questions. D03 and D04 concern the specified static elimination. The physical two-level CF identification assumes nonnegative effective flux. The one-hole count holds for n ≥ 2 and the comparison to B03 uses n ≥ 4.

- **IV.** [Hermanns et al.](https://arxiv.org/pdf/1009.4199#page=2) proposed the finite-size orbital count. The restricted comparison of [Chandran et al.](https://arxiv.org/pdf/1102.2218#page=9) and the particle-cut result of [Gangl et al.](https://arxiv.org/pdf/2507.06220v3#page=14) concern different rank statements. Paper IV bounds the orbital blocks at every Laughlin exponent and proves saturation for 2 and 3.
- **Mathematical inputs for IV.** [Matsumoto](https://arxiv.org/pdf/math/0608751#page=3) gives the finite norm formula and [Nazarov and Sklyanin](https://arxiv.org/pdf/1212.2781#page=6) the eigenoperators. Lemma 7 transfers the free-coefficient annihilator of [Bai, Gorsky and Kivinen](https://arxiv.org/pdf/1805.01593#page=7) to a monic polynomial using formal coordinates and [flat completion](https://stacks.math.columbia.edu/tag/00MB).
