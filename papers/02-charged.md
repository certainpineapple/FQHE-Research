# 完全投影 Jain 态的带电激发与局域约束

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex)

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

点击编号跳至推导。正文按 PDF 原页显示，检索和复制可用 PDF 或排版源文件。

球面磁通为 N<sub>φ</sub> = 2Q，有效磁通为 N<sub>φ</sub><sup>∗</sup> = 2Q<sup>∗</sup> = N<sub>φ</sub>−p(N−1)。N<sub>φ,0</sub> 表示原来 2n 粒子的闭壳磁通。m 表示相对角动量。

固定 p ≥ 1，从 N = 2n、N<sub>φ,0</sub> = p(2n−1)+n−2 的闭壳出发。C(a,b) 表示二项式系数。

上层挖洞给出投影前回旋能最低的分支。N = 8 闭壳加一磁通后，最低分支、全部两层像、局域核依次有 15、45、60 个态。三者逐层包含。[固定 h 的一般计数](05-holes.md#manyholes)

**[B01 · 两层投影的单射性](#injection)**

固定 p ≥ 1。有效磁通 N<sub>φ</sub><sup>∗</sup> ≥ 0、N ≥ N<sub>φ</sub><sup>∗</sup>+4 时，两层 CF 态乘 Δᵖ 再完全投影的映射单射。奇偶粒子数均适用。

**[B02 · 最低 CF 分支的反演](#inversion)**

从 N = 2n 的闭壳加 d 个磁通，最低分支维数为 C(n+d+1,2d)，1 ≤ d ≤ n+1。减 d 个磁通时为 C(n+3−d,2d)，n ≥ 3d、d ≥ 1。对每个 p 均可恢复 CF 系数。

**[B03 · 单准空穴的全部零模](#singlehole)**

N = 2n+1、N<sub>φ</sub> = (2p+1)n−1、n ≥ 4 时，局域核恰有 3n 个态。上层空穴、下层空穴、带集体激子的空穴依次给 n+2、n、n−2 个态，各为一个角动量多重态。

**[B04 · 单准粒子扇区无零模](#singleparticle)**

N = 2n+1、N<sub>φ</sub> = (2p+1)n−2、n ≥ 2 时局域母模型无零模。最低 CF 构型 (n−1,n+1,1) 投影后保留 L = (n+2)/2 的 n+3 个态。能谱排序待定。

**[B05 · 两条额外激子支](#excitons)**

N = 2n ≥ 8、N<sub>φ</sub> = p(2n−1)+n−1 时，从第二层向第三层做相干提升，在完整两层 CF 像之外得到 L = n−2 和 n−3 两支零模，共 4n−8 个独立方向。

**[B06 · 小尺寸的逐自旋计数](#smallshells)**

对每个 p，N = 7 的单空穴有 10 个零模。N = 8 的双空穴有 60 个零模，其中两层构型给 15+24+6 = 45 个，最低分支占前 15 个。两层像外另有 2V₂ ⊕ V₁ ⊕ 2V₀。

**[B07 · 双空穴的完整计数](#twoholes)**

N = 2n 闭壳加一个磁通，n = 2,…,7 时零模数依次为 11、28、60、100、144、189。n ≥ 8 时最低分支、两层像、局域核的维数为 C(n+2,2)、C(2n+2,2)、(9n²−11n+8)/2。式 (B.30)、(B.33) 给出各自旋重数。

**[C01 · 局域正项的多空穴下界](#support)**

取与磁通无关的最高权线性条件。若相应正项逐项湮灭所有充分大的闭壳，则 n ≥ 4 时双空穴至少有 (9n²−11n+8)/2 个零模。固定空穴数 Nₕ，零模与两层投影像的维数比下极限至少为 (3/2)<sup>Nₕ</sup>。见 (B.44)、(B.57)。

**[C02 · 允许正负抵消时的简并](#locality)**

旋转不变，体数与相对角动量截断固定。除标量外，每个局域矩阵元在固定最高权基下沿同一磁通代数函数分支，不另依赖 N。若所有充分大的闭壳态都是本征态，则充分大时单、双空穴各至少有 3n、(9n²−11n+8)/2 个态同能。此能量未必最低。

[Injection](#injection) · [Inversion](#inversion) · [Support](#support) · [Excitons](#excitons) · [SingleHole](#singlehole) · [SingleParticle](#singleparticle) · [SmallShells](#smallshells) · [TwoHoles](#twoholes) · [Locality](#locality) · [CaseTwoInversion](#casetwoinversion) · [CaseTwoInjection](#casetwoinjection) · [CaseTwoSupport](#casetwosupport) · [CaseTwoSingleHole](#casetwosinglehole) · [CaseTwoSingleParticle](#casetwosingleparticle) · [CaseTwoExcitons](#casetwoexcitons) · [CaseTwoLocality](#casetwolocality)

## Injection

**B01 · 两层投影与磁通计数**

![第 2 页](../pages/02-charged/02.png)

## Inversion

**B02 · 最低 CF 分支的反演**

![第 3 页](../pages/02-charged/03.png)

## Support

**C01 · 两层以外的局域零模**

![第 4 页](../pages/02-charged/04.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex)

## Excitons

**B05 · 额外态的 CF 激子表示**

![第 5 页](../pages/02-charged/05.png)

## SingleHole

**B03 · 单空穴恰有三个多重态**

![第 6 页](../pages/02-charged/06.png)

![第 7 页](../pages/02-charged/07.png)

![第 8 页](../pages/02-charged/08.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex)

## SingleParticle

**B04 · 单准粒子的投影和零模排除**

## SmallShells

**附录 B06 · 小尺寸的逐自旋计数**

![第 9 页](../pages/02-charged/09.png)

## TwoHoles

**B07 · 加一磁通的完整零模计数**

![第 10 页](../pages/02-charged/10.png)

![第 11 页](../pages/02-charged/11.png)

![第 12 页](../pages/02-charged/12.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex)

![第 13 页](../pages/02-charged/13.png)

![第 14 页](../pages/02-charged/14.png)

![第 15 页](../pages/02-charged/15.png)

![第 16 页](../pages/02-charged/16.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex)

![第 17 页](../pages/02-charged/17.png)

![第 18 页](../pages/02-charged/18.png)

## Locality

**C02 · 跨磁通的同能空间**

![第 19 页](../pages/02-charged/19.png)

## CaseTwoInversion

**附录 B02 · 2/5 · 加减磁通后的最低 CF 分支**

![第 20 页](../pages/02-charged/20.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex)

![第 21 页](../pages/02-charged/21.png)

![第 22 页](../pages/02-charged/22.png)

![第 23 页](../pages/02-charged/23.png)

## CaseTwoInjection

**附录 B01 · 2/5 · 全部两层态的单射性**

![第 24 页](../pages/02-charged/24.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex)

## CaseTwoSupport

**附录 C01 · 2/5 · 闭壳局部支撑与额外零模下界**

![第 25 页](../pages/02-charged/25.png)

![第 26 页](../pages/02-charged/26.png)

![第 27 页](../pages/02-charged/27.png)

## CaseTwoSingleHole

**附录 B03 · 2/5 · 单准空穴的精确分类**

![第 28 页](../pages/02-charged/28.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex)

![第 29 页](../pages/02-charged/29.png)

![第 30 页](../pages/02-charged/30.png)

![第 31 页](../pages/02-charged/31.png)

![第 32 页](../pages/02-charged/32.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex)

## CaseTwoSingleParticle

**附录 B04 · 2/5 · 单准粒子投影和零模排除**

![第 33 页](../pages/02-charged/33.png)

## CaseTwoExcitons

**附录 B05 · 2/5 · 两套额外多重态的激子构造**

![第 34 页](../pages/02-charged/34.png)

![第 35 页](../pages/02-charged/35.png)

![第 36 页](../pages/02-charged/36.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex)

## CaseTwoLocality

**附录 C02 · 2/5 · 允许正负抵消的固定局域规则**

![第 37 页](../pages/02-charged/37.png)

![第 38 页](../pages/02-charged/38.png)

![第 39 页](../pages/02-charged/39.png)

![第 40 页](../pages/02-charged/40.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex)
