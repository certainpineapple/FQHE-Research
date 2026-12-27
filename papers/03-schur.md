# 完全投影与局域相互作用的代价

[Overview](../README.md) · [English](03-schur.en.md) · [PDF](../pdf/03-schur.pdf) · [LaTeX](03-schur/zh.tex) · [Index](../RESULTS.md)

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

在 3/7 逐项零能地选出最高层单空穴需要体数随 N 线性增长。静态消元保留普通投影像。首次出现不衰减不可约谱宽的体数在 2/5 为五，在 3/7 为六。

[Technical supplement · 技术附录](../supplement/README.md) · [Review scope · 审查范围](../supplement/REVIEW.md)

证明入口　[F04](#particlesupport) · [F06](#orderjump) · [D01](#elimination) · [D02](#kernel) · [D03](#sphere) · [D04](#plane) · [D05](#threshold) · [D06](#widths) · [D07](#envelopes) · [M01](#commonslices) · [M02](#threeranks) · [M03](#threeclusters) · [M04](#globalproof)

<details><summary>精确命题、适用范围与证明入口</summary>

**[F04 · 选出最低分支所需的体数](#particlesupport)**

取 F03 的 s,h ≥ 1。k ≤ ⌊s/(p+1)⌋ 时，最低分支与两层像的 k 粒子支撑相同。s ≥ S(h) 时整个局域核也有相同支撑。要用半正定项之和恰好选出最低分支或两层像，最高体数至少为 1+⌊s/(p+1)⌋。允许系数随尺寸变化，轨道范围任意。

**[F06 · 完全投影改变粒子支撑的最低体数](#orderjump)**

球面闭壳 N 为偶数，p ≥ 1，k ≥ 3，N ≥ 2(p+1)k+4。保留 k 人及全部轨道，用半正定项精确选出粒子约化态的支撑。完全投影前所需最低体数为 2，投影后为 k。

**[D01 · 静态有效算符](#elimination)**

两条简并物理朗道能级上的两体接触项取相对总次数至 p−1 的全部系数。固定全 LLL 振幅做极小化，得到 S = A − B D⁺ B†。p = 2 取 TK 定标。

**[D02 · 消元后的精确零模](#kernel)**

有效磁通 N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−p(N−1) ≥ 0 时，ker S 是整个两层 CF 投影像。N ≥ N<sub>φ</sub><sup>∗</sup>+4 时维数为 C(2N<sub>φ</sub><sup>∗</sup>+4,N)。n ≥ 2 时闭壳唯一，单空穴保留两支共 (n+2)+n 个态，单准粒子无零模。

**[D03 · 无限远仍有能量差](#sphere)**

固定五个粒子，按平面极限下二体赝势 V<sub>p−1</sub> = 1 定标，球面两极的混合能量差趋于 δₚ > 0。p = 2 的精确值为 54130344250743 / 935358180945625。此极限不测量热力学能隙。

**[D04 · 四体和五体的长程谱宽](#plane)**

平面不可约五体块谱宽的下极限至少为 δₚ > 0。p ≥ 3 时不可约四体的谱宽下极限也严格为正。p = 2 的五体谱宽在所有 M ≥ 200 大于 0.05787。

**[D05 · 首次不衰减的体数](#threshold)**

三体不可约项在 M ≥ 3p+8 恒为零。p = 1、2 时四体项指数衰减。故静态消元后谱宽不衰减的最低体数在 p = 1、2 时为五，p ≥ 3 时为四。

**[D06 · 四体谱宽的两个极限](#widths)**

对式 (D.2) 和每个 p ≥ 3，两个极限都由有限对矩阵给出。在费米 2/9，偶数 M 的四体谱宽趋于 19684/39429，奇数 M 时趋于 5453/217646。

**[D07 · 谱宽正下界的有限起点](#envelopes)**

式 (D.47) 给出谱宽超过对应分簇能量差一半的充分阈值。五体适用于 p ≥ 1，四体适用于 p ≥ 3。2/9 时四体从 M = 130、五体从 M = 253 起成立。阈值未必最优。

**[M01 · 3/7 单空穴的逐项选态下界](#selectioncost)** · [证明](#commonslices)

在 L01 的球面上，m ≥ 2k+3 时，使最高层整支逐项零能的至多 k 体局部正项也湮灭全部 4m−2 个零模。单独选出最高层整支所需体数随 N 线性增长。

**[M02 · 三条电子朗道能级的静态消元](#static)** · [证明](#threeranks)

球面指定二体投影模型的静态 Schur 补在非负有效磁通的核为前三层普通 CF 投影像。闭壳 n ≥ 3 在 Nφ = 7n−6、7n−5、7n−4 的维数依次为 0、1、C(3n+3,3)。

**[M03 · 不可约项的远距谱宽](#persistent)** · [证明](#threeclusters)

M02 的包含排除不可约项在平面固定大相对次数块中，五体谱宽趋零，每个固定六体及以上体数的谱宽下极限为正。两层 2/5 首次出现该现象的体数为五。

**[M04 · 闭壳静态算符的整体近似代价](#approximation)** · [证明](#globalproof)

3/7 闭壳上精确表示 M02 需要 Θ(N) 体。固定 k ≥ 2，整个电子 LLL 上的最佳至多 k 体算符范数误差为 Θ(N)，二体投影本征值取 1。

</details>

## Selection

**投影后用局域项选择准空穴**

## Distance

**静态消元留下的长程贡献**

![第 2 页](../pages/03-schur/02.png)

![第 3 页](../pages/03-schur/03.png)

## SelectionThree

**三层单空穴的三个空间**

## SelectionCost

**M01 · 逐项零能选择的体数下界**

## Static

**M02 · 三条电子能级上的二体投影**

![第 4 页](../pages/03-schur/04.png)

[Overview](../README.md) · [English](03-schur.en.md) · [PDF](../pdf/03-schur.pdf) · [LaTeX](03-schur/zh.tex) · [Index](../RESULTS.md)

## Persistent

**M03 · 六体项的分簇检验**

## Approximation

**M04 · 整个电子 LLL 上的算符范数**

## ThreeRanks

**附录 · 三层投影的维数与有限判据**

![第 5 页](../pages/03-schur/05.png)

## CommonSlices

**附录 · M01 的三层共同支撑**

![第 6 页](../pages/03-schur/06.png)

![第 7 页](../pages/03-schur/07.png)

![第 8 页](../pages/03-schur/08.png)

[Overview](../README.md) · [English](03-schur.en.md) · [PDF](../pdf/03-schur.pdf) · [LaTeX](03-schur/zh.tex) · [Index](../RESULTS.md)

## ThreeClusters

**附录 · M03 的分簇极限**

![第 9 页](../pages/03-schur/09.png)

![第 10 页](../pages/03-schur/10.png)

![第 11 页](../pages/03-schur/11.png)

## GlobalProof

**附录 · M04 的两个范数检验**

![第 12 页](../pages/03-schur/12.png)

[Overview](../README.md) · [English](03-schur.en.md) · [PDF](../pdf/03-schur.pdf) · [LaTeX](03-schur/zh.tex) · [Index](../RESULTS.md)

![第 13 页](../pages/03-schur/13.png)

![第 14 页](../pages/03-schur/14.png)

## Elimination

**附录 · D01 · 两条简并朗道能级上的接触模型**

![第 15 页](../pages/03-schur/15.png)

![第 16 页](../pages/03-schur/16.png)

[Overview](../README.md) · [English](03-schur.en.md) · [PDF](../pdf/03-schur.pdf) · [LaTeX](03-schur/zh.tex) · [Index](../RESULTS.md)

## Kernel

**附录 · D02 · 消元后的完整核**

![第 17 页](../pages/03-schur/17.png)

![第 18 页](../pages/03-schur/18.png)

## Sphere

**附录 · D03 · 分离两簇的能量差**

![第 19 页](../pages/03-schur/19.png)

![第 20 页](../pages/03-schur/20.png)

[Overview](../README.md) · [English](03-schur.en.md) · [PDF](../pdf/03-schur.pdf) · [LaTeX](03-schur/zh.tex) · [Index](../RESULTS.md)

## Plane

**附录 · D04 · 不可约高体项的长程尾部**

![第 21 页](../pages/03-schur/21.png)

![第 22 页](../pages/03-schur/22.png)

## Threshold

**附录 · D05 · 首次出现不衰减谱宽的体数**

![第 23 页](../pages/03-schur/23.png)

![第 24 页](../pages/03-schur/24.png)

[Overview](../README.md) · [English](03-schur.en.md) · [PDF](../pdf/03-schur.pdf) · [LaTeX](03-schur/zh.tex) · [Index](../RESULTS.md)

![第 25 页](../pages/03-schur/25.png)

## Widths

**附录 · D06 · 四体谱宽的两个极限**

![第 26 页](../pages/03-schur/26.png)

## Envelopes

**附录 · D07 · 谱宽正下界的有限起点**

![第 27 页](../pages/03-schur/27.png)

![第 28 页](../pages/03-schur/28.png)

[Overview](../README.md) · [English](03-schur.en.md) · [PDF](../pdf/03-schur.pdf) · [LaTeX](03-schur/zh.tex) · [Index](../RESULTS.md)

## TKElimination

**附录 · D01 · 2/5 · 静态消元与变分公式**

![第 29 页](../pages/03-schur/29.png)

## TKKernel

**附录 · D02 · 2/5 · 零模空间与投影像**

![第 30 页](../pages/03-schur/30.png)

## TKSphere

**附录 · D03 · 2/5 · 球面两极的能量不可加性**

![第 31 页](../pages/03-schur/31.png)

![第 32 页](../pages/03-schur/32.png)

[Overview](../README.md) · [English](03-schur.en.md) · [PDF](../pdf/03-schur.pdf) · [LaTeX](03-schur/zh.tex) · [Index](../RESULTS.md)

![第 33 页](../pages/03-schur/33.png)

## TKPlane

**附录 · D04 · 2/5 · 平面不可约五体项的严格下界**

![第 34 页](../pages/03-schur/34.png)

![第 35 页](../pages/03-schur/35.png)

![第 36 页](../pages/03-schur/36.png)

[Overview](../README.md) · [English](03-schur.en.md) · [PDF](../pdf/03-schur.pdf) · [LaTeX](03-schur/zh.tex) · [Index](../RESULTS.md)

## PairLayers

**附录 · 有限磁通下的一阶行空间**

![第 37 页](../pages/03-schur/37.png)

![第 38 页](../pages/03-schur/38.png)

![第 39 页](../pages/03-schur/39.png)

![第 40 页](../pages/03-schur/40.png)

[Overview](../README.md) · [English](03-schur.en.md) · [PDF](../pdf/03-schur.pdf) · [LaTeX](03-schur/zh.tex) · [Index](../RESULTS.md)

![第 41 页](../pages/03-schur/41.png)

![第 42 页](../pages/03-schur/42.png)

![第 43 页](../pages/03-schur/43.png)

## ParticleSupport

**附录 · F04 · 最低 CF 分支的粒子支撑与体数下界**

![第 44 页](../pages/03-schur/44.png)

[Overview](../README.md) · [English](03-schur.en.md) · [PDF](../pdf/03-schur.pdf) · [LaTeX](03-schur/zh.tex) · [Index](../RESULTS.md)

![第 45 页](../pages/03-schur/45.png)

![第 46 页](../pages/03-schur/46.png)

![第 47 页](../pages/03-schur/47.png)

![第 48 页](../pages/03-schur/48.png)

[Overview](../README.md) · [English](03-schur.en.md) · [PDF](../pdf/03-schur.pdf) · [LaTeX](03-schur/zh.tex) · [Index](../RESULTS.md)

## OrderJump

**附录 F06 · 粒子切割后的最小相互作用体数**

![第 49 页](../pages/03-schur/49.png)

![第 50 页](../pages/03-schur/50.png)

[Overview](../README.md) · [English](03-schur.en.md) · [PDF](../pdf/03-schur.pdf) · [LaTeX](03-schur/zh.tex) · [Index](../RESULTS.md)
