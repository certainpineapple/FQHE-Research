# 两层 Jain 序列的精确六体母哈密顿量

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex)

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

点击编号跳至推导。正文按 PDF 原页显示，检索和复制可用 PDF 或排版源文件。

球面磁通为 N<sub>φ</sub> = 2Q，有效磁通为 N<sub>φ</sub><sup>∗</sup> = 2Q<sup>∗</sup> = N<sub>φ</sub>−p(N−1)。N<sub>φ,0</sub> 表示原来 2n 粒子的闭壳磁通。m 表示相对角动量。

**[A01 · 唯一最密零模](#parent)**

球面上 N = 2n ≥ 4，p 为正整数。磁通 N<sub>φ</sub> = p(N−1)+n−2 时，完全投影的两层 Jain 态是唯一零模。更低磁通无零模。偶 p 为费米子，奇 p 为玻色子。

**[A02 · 聚类约束的完整核](#clustering)**

在目标磁通，二至五体约束恰好留下 floor((N+2)/4) 个旋转单态。它们由各正整数 q 的投影态乘以 Δ 的 p−q 次幂张成。加入同一系列的全部重合阶下界也不会缩小这个空间。

**[A03 · 六体条件的秩](#geometry)**

取 d = floor((N+2)/4)。当 N ≥ 6 时，候选空间的对偶由次数至多 d、满足 2f′(0)+nf(0) = 0 的多项式表示。六体测量恰好张满 f(3+1/p) = 0 的子空间，秩为 d−1。

**[A04 · 指定构型的振幅](#transfer)**

任意 p,q ≥ 1、n ≥ 3，式 (7) 的 R、S 串由两个 2 × 2 矩阵给出，目标态取 q = p。仅限指定成对指数，按根系数归一化。

**[A05 · 固定截断下六体最小性](#minimality)**

固定正整数 p 和相对角动量上限 T。对每个充分大的闭壳层，若旋转不变、最高五体的相互作用以投影 Jain 态为本征态，同能空间必包含 A02 的全部 ⌊(N+2)/4⌋ 个单态。允许正负抵消和逐尺寸选取系数。各体数共同截断时，T ≥ 15p+3 时用六体即可使目标态成为非简并本征态。低于该值时任何体数都不够。

**[A06 · 等核模型的最少项数](#reduction)**

保留原二体排斥及三至六体在 3p−3、6p−2、10p、15p+3 各一个多重态，任意磁通等核。在同一 N<sub>φ</sub> ≥ 5p+1 同时匹配二至六粒子的核，最少需 ⌊(p−1)/2⌋+4 个正投影多重态。只要求闭壳唯一时，另见第 14 节的条件。

**[A07 · 显式局域接触算符](#contact)**

对每个正整数 p，接触导数在整个最低朗道能级逐项还原精简算符。保留二体项，另用 3p−3、6p−2、10p、15p+3 阶导数。完整模型与精简模型的非零谱可以不同。

**[A08 · Jain 根构型下的受挤压单态](#squeezing)**

任意闭壳层上，Jain 根支配的旋转单态空间恰等于 A02 的聚类核。取 p = 2 即证 Regnault、Bernevig 与 Haldane 的 2009 年计数猜想。按最多配对数构造的图多项式给出独立证明及一组显式基。

**[A09 · 固定总次数的旋转平均](#rotation)**

固定总次数的检验收集该次数的全部系数，可排斥多个多重态。闭壳 N = 2n、n ≥ 3 时，六体次数 15p+3 的旋转平均与 A01 等核。n = 2 用四体次数 6p。多加 h 个磁通时，n ≥ 4+5h 足够。p = 2、n = 3、h = 1 时两核维数为 36 和 28。

**六体条件**　对每个子集，分别排斥低于 (p−1, 3p−1, 6p, 10p+1) 的二至五体通道。在六体 m = 15p+3 处只排斥一个多重态。以下等式使用式 (16) 定义的标号单项式系数。

> (3p+1)² a₁₁ + (9p³+43p²+19p+1) a₀₁ − 4(p−1)²(2p+1) a₀₀ = 0

[2/5 · m = 33](#functional)　49 a₁₁ + 283 a₀₁ − 20 a₀₀ = 0

[A09](#rotation) 的单个旋转平均算符可以排斥多个多重态。[系数方程与维数复算](../VERIFICATION.md#rotation)

[Geometry](#geometry) · [Clustering](#clustering) · [Functional](#functional) · [Parent](#parent) · [Transfer](#transfer) · [Minimality](#minimality) · [Reduction](#reduction) · [Contact](#contact) · [Squeezing](#squeezing) · [Rotation](#rotation)

## Geometry

**A03 · 参数曲线与系数坐标**

![第 2 页](../pages/01-jain/02.png)

![第 3 页](../pages/01-jain/03.png)

![第 4 页](../pages/01-jain/04.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex)

![第 5 页](../pages/01-jain/05.png)

## Clustering

**A02 · 全空间上界和竞争态的完备性**

![第 6 页](../pages/01-jain/06.png)

![第 7 页](../pages/01-jain/07.png)

## Functional

**A03 · 六体泛函的构造**

![第 8 页](../pages/01-jain/08.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex)

![第 9 页](../pages/01-jain/09.png)

## Parent

**A01 · 唯一性与最密性**

![第 10 页](../pages/01-jain/10.png)

![第 11 页](../pages/01-jain/11.png)

![第 12 页](../pages/01-jain/12.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex)

## Transfer

**A04 · 两个传递矩阵与指定构型的振幅**

![第 13 页](../pages/01-jain/13.png)

## Minimality

**A05 · 固定赝势截断下的最小体数**

![第 14 页](../pages/01-jain/14.png)

![第 15 页](../pages/01-jain/15.png)

![第 16 页](../pages/01-jain/16.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex)

![第 17 页](../pages/01-jain/17.png)

![第 18 页](../pages/01-jain/18.png)

![第 19 页](../pages/01-jain/19.png)

![第 20 页](../pages/01-jain/20.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex)

![第 21 页](../pages/01-jain/21.png)

## Reduction

**A06 · 四个禁戒多重态与等核精简**

![第 22 页](../pages/01-jain/22.png)

![第 23 页](../pages/01-jain/23.png)

## Contact

**A07 · 接触积分与正交投影的算符恒等式**

![第 24 页](../pages/01-jain/24.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex)

![第 25 页](../pages/01-jain/25.png)

![第 26 页](../pages/01-jain/26.png)

![第 27 页](../pages/01-jain/27.png)

![第 28 页](../pages/01-jain/28.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex)

![第 29 页](../pages/01-jain/29.png)

![第 30 页](../pages/01-jain/30.png)

![第 31 页](../pages/01-jain/31.png)

## Squeezing

**A08 · Jain 根构型下的受挤压单态**

![第 32 页](../pages/01-jain/32.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex)

![第 33 页](../pages/01-jain/33.png)

![第 34 页](../pages/01-jain/34.png)

![第 35 页](../pages/01-jain/35.png)

![第 36 页](../pages/01-jain/36.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex)

![第 37 页](../pages/01-jain/37.png)

![第 38 页](../pages/01-jain/38.png)

![第 39 页](../pages/01-jain/39.png)

## Rotation

**附录 A09 · 固定总次数的旋转平均**

![第 40 页](../pages/01-jain/40.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex)

![第 41 页](../pages/01-jain/41.png)

![第 42 页](../pages/01-jain/42.png)

![第 43 页](../pages/01-jain/43.png)

[Overview](../README.md) · [English](01-jain.en.md) · [PDF](../pdf/01-jain.pdf) · [LaTeX](01-jain/zh.tex)
