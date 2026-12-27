# 完全投影两层 Jain 态的精确局域母哈密顿量

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex) · [Index](../RESULTS.md)

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

球面两层 2/(2p+1) 序列取整数 p ≥ 1。闭壳磁通下，二至五体条件留下 ⌊(N+2)/4⌋ 个单态。再排斥一个六体方向，完全投影 Jain 态成为唯一最密零模。费米序列上，同体数各组施加相同旋转标量。若至多五体、保持该态为本征态且 limsup T<sub>N</sub>/N < 1/2，则充分大时所有这些单态同能。

[Review scope · 审查范围](../supplement/REVIEW.md)

在 2/5，新增的六体投影是相对角动量 33 下的一条线性约束。系数的定义见式 (I.3)。

> 49 a₁₁ + 283 a₀₁ − 20 a₀₀ = 0

证明入口　[A01](#parent) · [A02](#clustering) · [A03](#geometry) · [A04](#transfer) · [A05](#minimality) · [A06](#reduction) · [A07](#contact) · [A08](#squeezing) · [A09](#rotation) · [A10](#growing)

<details><summary>精确命题、适用范围与证明入口</summary>

**[A01 · 唯一最密零模](#parent)**

球面上 N = 2n ≥ 4，p 为正整数。磁通 N<sub>φ</sub> = p(N−1)+n−2 时，完全投影的两层 Jain 态是唯一零模。更低磁通无零模。偶 p 为费米子，奇 p 为玻色子。

**[A02 · 聚类约束的完整核](#clustering)**

在目标磁通，二至五体约束恰好留下 floor((N+2)/4) 个旋转单态。它们由各正整数 q 的投影态乘以 Δ 的 p−q 次幂张成。加入同一系列的全部重合阶下界也不会缩小这个空间。

**[A03 · 六体条件的秩](#geometry)**

取 d = floor((N+2)/4)。当 N ≥ 6 时，候选空间的对偶由次数至多 d、满足 2f′(0)+nf(0) = 0 的多项式表示。六体测量恰好张满 f(3+1/p) = 0 的子空间，秩为 d−1。

**[A04 · 指定构型的振幅](#transfer)**

任意 p,q ≥ 1、n ≥ 3，式 (7) 的 R、S 串由两个 2 × 2 矩阵给出，目标态取 q = p。仅限指定成对指数，按根系数归一化。

**[A05 · 固定截断下六体最小性](#minimality)**

固定正整数 p 和相对角动量上限 T。对每个充分大的闭壳层，对相同体数各组施加同一旋转标量。若最高五体的相互作用以投影 Jain 态为本征态，同能空间必包含 A02 的全部 ⌊(N+2)/4⌋ 个单态。允许正负抵消和逐尺寸选取系数。各体数共同截断时，T ≥ 15p+3 时用六体即可使目标态成为非简并本征态。低于该值时任何体数都不够。

**[A06 · 等核模型的最少项数](#reduction)**

保留原二体排斥及三至六体在 3p−3、6p−2、10p、15p+3 各一个多重态，任意磁通等核。在同一 N<sub>φ</sub> ≥ 5p+1 同时匹配二至六粒子的核，最少需 ⌊(p−1)/2⌋+4 个正投影多重态。只要求闭壳唯一时，另见第 14 节的条件。

**[A07 · 显式局域接触算符](#contact)**

对每个正整数 p，接触导数在整个最低朗道能级逐项还原精简算符。保留二体项，另用 3p−3、6p−2、10p、15p+3 阶导数。完整模型与精简模型的非零谱可以不同。

**[A08 · Jain 根构型下的受挤压单态](#squeezing)**

任意闭壳层上，Jain 根支配的旋转单态空间恰等于 A02 的聚类核。取 p = 2 即证 Regnault、Bernevig 与 Haldane 的 2009 年计数猜想。按最多配对数构造的图多项式给出独立证明及一组显式基。

**[A09 · 固定总次数的旋转平均](#rotation)**

固定总次数的检验收集该次数的全部系数，可排斥多个多重态。闭壳 N = 2n、n ≥ 3 时，六体次数 15p+3 的旋转平均与 A01 等核。n = 2 用四体次数 6p。多加 h 个磁通时，n ≥ 4+5h 足够。p = 2、n = 3、h = 1 时两核维数为 36 和 28。

**[A10 · 增长截断下的六体最小性](#growing)**

球面正偶数 p 固定，同体数各组取相同作用。二至五体旋转标量的相对角动量截断满足 limsup T<sub>N</sub>/N < 1/2 时，即使允许正负项随尺寸变化，只要闭壳投影 Jain 态是本征态，充分大时整个低体聚类核都与它同能。

</details>

## Microscopic

**完全投影后的局域相互作用**

## Select

**六粒子关联解除简并**

![第 2 页](../pages/01-jain/02.png)

![第 3 页](../pages/01-jain/03.png)

## Geometry

**附录 · A03 · 参数曲线与系数坐标**

![第 4 页](../pages/01-jain/04.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex) · [Index](../RESULTS.md)

![第 5 页](../pages/01-jain/05.png)

![第 6 页](../pages/01-jain/06.png)

![第 7 页](../pages/01-jain/07.png)

![第 8 页](../pages/01-jain/08.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex) · [Index](../RESULTS.md)

## Clustering

**附录 · A02 · 全空间上界和竞争态的完备性**

![第 9 页](../pages/01-jain/09.png)

## Functional

**附录 · A03 · 六体泛函的构造**

![第 10 页](../pages/01-jain/10.png)

![第 11 页](../pages/01-jain/11.png)

## Parent

**附录 · A01 · 唯一性与最密性**

![第 12 页](../pages/01-jain/12.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex) · [Index](../RESULTS.md)

![第 13 页](../pages/01-jain/13.png)

![第 14 页](../pages/01-jain/14.png)

![第 15 页](../pages/01-jain/15.png)

## Transfer

**附录 · A04 · 两个传递矩阵与指定构型的振幅**

## Minimality

**附录 · A05 · 固定赝势截断下的最小体数**

![第 16 页](../pages/01-jain/16.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex) · [Index](../RESULTS.md)

![第 17 页](../pages/01-jain/17.png)

![第 18 页](../pages/01-jain/18.png)

![第 19 页](../pages/01-jain/19.png)

![第 20 页](../pages/01-jain/20.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex) · [Index](../RESULTS.md)

![第 21 页](../pages/01-jain/21.png)

![第 22 页](../pages/01-jain/22.png)

![第 23 页](../pages/01-jain/23.png)

![第 24 页](../pages/01-jain/24.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex) · [Index](../RESULTS.md)

## Reduction

**附录 · A06 · 四个禁戒多重态与等核精简**

![第 25 页](../pages/01-jain/25.png)

![第 26 页](../pages/01-jain/26.png)

## Contact

**附录 · A07 · 接触积分与正交投影的算符恒等式**

![第 27 页](../pages/01-jain/27.png)

![第 28 页](../pages/01-jain/28.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex) · [Index](../RESULTS.md)

![第 29 页](../pages/01-jain/29.png)

![第 30 页](../pages/01-jain/30.png)

![第 31 页](../pages/01-jain/31.png)

![第 32 页](../pages/01-jain/32.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex) · [Index](../RESULTS.md)

![第 33 页](../pages/01-jain/33.png)

![第 34 页](../pages/01-jain/34.png)

## Squeezing

**附录 · A08 · Jain 根构型下的受挤压单态**

![第 35 页](../pages/01-jain/35.png)

![第 36 页](../pages/01-jain/36.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex) · [Index](../RESULTS.md)

![第 37 页](../pages/01-jain/37.png)

![第 38 页](../pages/01-jain/38.png)

![第 39 页](../pages/01-jain/39.png)

![第 40 页](../pages/01-jain/40.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex) · [Index](../RESULTS.md)

![第 41 页](../pages/01-jain/41.png)

![第 42 页](../pages/01-jain/42.png)

## Rotation

**附录 · A09 · 固定总次数的旋转平均**

![第 43 页](../pages/01-jain/43.png)

![第 44 页](../pages/01-jain/44.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex) · [Index](../RESULTS.md)

![第 45 页](../pages/01-jain/45.png)

## Growing

**附录 A10 · 允许赝势截断随粒子数增长**

![第 46 页](../pages/01-jain/46.png)

![第 47 页](../pages/01-jain/47.png)

![第 48 页](../pages/01-jain/48.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex) · [Index](../RESULTS.md)
