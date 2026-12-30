# Jain 母模型的带电激发与复合费米子构型

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

两层闭壳每增加一个磁通产生两个空穴。JK、完全投影和单幂 HC 的计数遵从同一渐近比例，三者完整准空穴空间之间的最大重叠却指数衰减。另给出完全投影的单孔、单准粒子、升层代价和三层 3/7 的带电扇区。

[Technical supplement · 技术附录](../supplement/README.md) · [Review scope · 审查范围](../supplement/REVIEW.md)

[Jain–Kamilla and hard-core projection · 投影方法与母模型](../JK.md)

证明入口　[B01](#injection) · [B02](#inversion) · [B03](#singlehole) · [B04](#singleparticle) · [B05](#excitons) · [B06](#smallshells) · [B07](#twoholes) · [F03](#manyholes) · [B08](#filtration) · [B09](#eightcf) · [G02](#freetorushole) · [G03](#toruspromotion) · [C01](#support) · [C02](#locality) · [B10](#promotionproof) · [L01](#characters) · [L02](#holecharacters) · [L03](#particleproof) · [L04](#moments) · [JK09](#fluxholesproof) · [JK10](#kernelanglesproof)

<details><summary>精确命题、适用范围与证明入口</summary>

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

**[F03 · 固定任意空穴数的完整计数](#manyholes)**

球面上 N = 2s+h+4，N<sub>φ</sub><sup>∗</sup> = s+h，h 为空穴数。s ≥ S(h) 时，最低分支、两层像、局域核的维数为 C(s+h+3,h)、C(N+h,h)、∑<sub>r=0</sub><sup>h</sup> C(s+r−1,r) C(N+h−2r,h−r)。r = 0 时第一因子取 1。固定 h，三者之比趋于 1 ∶ 2<sup>h</sup> ∶ 3<sup>h</sup>。正文给出角动量分解和充分阈值 S(h)。

**[B08 · 零模所需的最低升层人数](#filtration)**

球面固定 p ≥ 1 和空穴数 h ≥ 1，先张成至多 r 人升出前两层的投影态，再与零模空间相交。充分大时全覆盖恰需 h 人。最低需 r 人的新维数占比趋于 C(h,r)(1/3)<sup>r</sup>(2/3)<sup>h−r</sup>。

**[B09 · 八电子双空穴中的最后一个单态](#eightcf)**

球面 N = 8，p = 2，N<sub>φ</sub> = 17。两层像有 45 维。一人升到 Λ₂ 后交空间为 54 维，允许所有单人升层后为 59 维，升到 Λ₃ 已足够。最后一个 L = 0 方向需两人升层，升至 Λ₂ 即可。

**[G02 · 环面自由单空穴的第三支](#freetorushole)**

正偶数 p，N = 2n+1 ≥ 9，N<sub>φ</sub> = pN+n+1。任意形状及共同电子扭转下，两层投影像有 2N<sub>φ</sub> 维，未钉扎局域核有 3N<sub>φ</sub> 维。允许所有相容的内部扭转与整体磁平移。乘子的 p 份满层行列式取同一扭转。上层删轨张成 Nφ 维，下层删轨在商中再贡献 Nφ 维。

**[G03 · 环面单空穴所需的高层构型](#toruspromotion)**

在 G02 的条件下，一人升层至多到 ⌊pN N<sub>φ</sub>/(n+1)⌋ 即可覆盖。除形状参数的离散例外集外，单人只升至 Λ₂ 不能给出两层像外的新零模。

**[C01 · 局域正项的多空穴下界](#support)**

取与磁通无关的最高权线性条件。若相应正项逐项湮灭所有充分大的闭壳，则 n ≥ 4 时双空穴至少有 (9n²−11n+8)/2 个零模。固定空穴数 Nₕ，零模与两层投影像的维数比下极限至少为 (3/2)<sup>Nₕ</sup>。见 (B.44)、(B.57)。

**[C02 · 允许正负抵消时的简并](#locality)**

旋转不变，体数与相对角动量截断固定。除标量外，每个局域矩阵元在固定最高权基下沿同一磁通代数函数分支，不另依赖 N。若所有充分大的闭壳态都是本征态，则充分大时单、双空穴各至少有 3n、(9n²−11n+8)/2 个态同能。此能量未必最低。

**[B10 · 两层单激子所需的最高层号](#levelcost)** · [证明](#promotionproof)

2/5 双空穴 N = 2n、Nφ = 5n−3、n ≥ 12。至多一人升层的累计零模有 4n²−n−6 维。张满它的最小最高层号为 n−4（从零起）。余下 (n−4)(n−5)/2 维要升两人。

**[L01 · 3/7 单空穴的第四支](#fourth)** · [证明](#characters)

球面 N = 3m−1、Nφ = 7m−7、m ≥ 4。十体模型零模 4m−2 维，前三层单洞有 3m 维。第四支自旋 (m−3)/2 来自占据 (m−2,m,m,1) 的相干组合。

**[L02 · 3/7 固定空穴数的计数](#many)** · [证明](#holecharacters)

固定 h，N = 3m−h、Nφ = 7m−2h−5。最低分支、三层投影像、十体核的维数比趋于 1 ∶ 3ʰ ∶ 4ʰ。h = 2,3 时给出充分大 m 的完整自旋分解。

**[L03 · 3/7 的单准粒子](#particle)** · [证明](#particleproof)

N = 3m+1、Nφ = 7m−3、m ≥ 3。九加十体核为零。最低 CF 构型投影后保留完整自旋 (m+3)/2。十体单项的无核结论从 m = 4 起。

**[L04 · 单准粒子试探态的谱权重](#spectral)** · [证明](#moments)

在 L03 中按标号单项式系数范数定义两项并同乘 Nφ 的负 104 次幂。固定任意正整数 r，充分大时任意 r 个等宽小能窗外仍有正的尺寸一致权重，窗宽和下界可依赖 r。未给实用数值。

**[JK09 · 三种投影的准空穴计数](#fluxholes)** · [证明](#fluxholesproof)

球面两层闭壳 N=2n≥4，固定正偶数 p，极限填充为 2/(2p+1)。固定增加的磁通数 δ<sub>φ</sub>≥1，空穴数 h=2δ<sub>φ</sub>。对 JK、完全投影和单幂 HC 中的每一种，最低 CF 支、两层留洞的投影像、完整零模空间的维数比各趋于 1 ∶ 2<sup>h</sup> ∶ 3<sup>h</sup>。增加一个磁通的角动量计数覆盖每个闭壳，增加两个或更多磁通时，n≥13δ<sub>φ</sub>−1 是计数公式的充分条件。

**[JK10 · 完整准空穴空间的最大重叠](#kernelangles)** · [证明](#kernelanglesproof)

球面两层闭壳 N=2n，固定正偶数 p 和 0&lt;ε&lt;1/10。增加的磁通数 δ<sub>φ</sub> 可为零，也可随 N 增长，要求 0≤δ<sub>φ</sub>/N≤1/10−ε。在充分大闭壳上，参数 t,u∈[3,4] 的两个完整零模空间之间，最大重叠振幅至多 exp[−cN(t−u)²]，c&gt;0 与 N、额外磁通及 t,u 无关。只增加一个磁通且 N≥14 时，不同实参数 t,u≥3 对应的两核交集为零。

</details>

## Vacancies

**自由准空穴的三重计数**

![第 2 页](../pages/02-charged/02.png)

## FluxHoles

**JK09 · 三种投影下的额外准空穴零模**

![第 3 页](../pages/02-charged/03.png)

![第 4 页](../pages/02-charged/04.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

## KernelAngles

**JK10 · 两个完整准空穴空间的最大重叠**

![第 5 页](../pages/02-charged/05.png)

## Promotion

**升层人数与零模数**

![第 6 页](../pages/02-charged/06.png)

## LevelCost

**B10 · 升层人数与最高层号**

## GeometryChange

**球面与环面的单空穴比较**

## Fourth

**L01 · 三层的单空穴**

![第 7 页](../pages/02-charged/07.png)

## Many

**L02 · 多空穴的完整计数与首项**

## Particle

**L03 · 单准粒子磁通的非零投影与空核**

## Spectral

**L04 · 单准粒子试探态的谱权重**

![第 8 页](../pages/02-charged/08.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

## Injection

**附录 · B01 · 两层投影与磁通计数**

![第 9 页](../pages/02-charged/09.png)

## Inversion

**附录 · B02 · 最低 CF 分支的反演**

![第 10 页](../pages/02-charged/10.png)

![第 11 页](../pages/02-charged/11.png)

## Support

**附录 · C01 · 两层以外的局域零模**

![第 12 页](../pages/02-charged/12.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

## Excitons

**附录 · B05 · 额外态的 CF 激子表示**

![第 13 页](../pages/02-charged/13.png)

## SingleHole

**附录 · B03 · 单空穴恰有三个多重态**

![第 14 页](../pages/02-charged/14.png)

![第 15 页](../pages/02-charged/15.png)

## SingleParticle

**附录 · B04 · 单准粒子的投影和零模排除**

![第 16 页](../pages/02-charged/16.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

## SmallShells

**附录 · B06 · 小尺寸的逐自旋计数**

![第 17 页](../pages/02-charged/17.png)

## TwoHoles

**附录 · B07 · 加一磁通的完整零模计数**

![第 18 页](../pages/02-charged/18.png)

![第 19 页](../pages/02-charged/19.png)

![第 20 页](../pages/02-charged/20.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 21 页](../pages/02-charged/21.png)

![第 22 页](../pages/02-charged/22.png)

![第 23 页](../pages/02-charged/23.png)

![第 24 页](../pages/02-charged/24.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 25 页](../pages/02-charged/25.png)

## Locality

**附录 · C02 · 跨磁通的同能空间**

![第 26 页](../pages/02-charged/26.png)

## CaseTwoInversion

**附录 · B02 · 2/5 · 加减磁通后的最低 CF 分支**

![第 27 页](../pages/02-charged/27.png)

![第 28 页](../pages/02-charged/28.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 29 页](../pages/02-charged/29.png)

![第 30 页](../pages/02-charged/30.png)

## CaseTwoInjection

**附录 · B01 · 2/5 · 全部两层态的单射性**

![第 31 页](../pages/02-charged/31.png)

## CaseTwoSupport

**附录 · C01 · 2/5 · 闭壳局部支撑与额外零模下界**

![第 32 页](../pages/02-charged/32.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 33 页](../pages/02-charged/33.png)

![第 34 页](../pages/02-charged/34.png)

## CaseTwoSingleHole

**附录 · B03 · 2/5 · 单准空穴的精确分类**

![第 35 页](../pages/02-charged/35.png)

![第 36 页](../pages/02-charged/36.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 37 页](../pages/02-charged/37.png)

![第 38 页](../pages/02-charged/38.png)

![第 39 页](../pages/02-charged/39.png)

## CaseTwoSingleParticle

**附录 · B04 · 2/5 · 单准粒子投影和零模排除**

![第 40 页](../pages/02-charged/40.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

## CaseTwoExcitons

**附录 · B05 · 2/5 · 两套额外多重态的激子构造**

![第 41 页](../pages/02-charged/41.png)

![第 42 页](../pages/02-charged/42.png)

## CaseTwoLocality

**附录 · C02 · 2/5 · 允许正负抵消的固定局域规则**

![第 43 页](../pages/02-charged/43.png)

![第 44 页](../pages/02-charged/44.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 45 页](../pages/02-charged/45.png)

![第 46 页](../pages/02-charged/46.png)

## ManyHoles

**附录 · F03 · 固定空穴数的完整零模计数**

![第 47 页](../pages/02-charged/47.png)

![第 48 页](../pages/02-charged/48.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 49 页](../pages/02-charged/49.png)

![第 50 页](../pages/02-charged/50.png)

![第 51 页](../pages/02-charged/51.png)

![第 52 页](../pages/02-charged/52.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 53 页](../pages/02-charged/53.png)

![第 54 页](../pages/02-charged/54.png)

![第 55 页](../pages/02-charged/55.png)

## FluxHolesProof

**附录 · JK09 · 两层投影的反演与完整核计数**

![第 56 页](../pages/02-charged/56.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 57 页](../pages/02-charged/57.png)

![第 58 页](../pages/02-charged/58.png)

![第 59 页](../pages/02-charged/59.png)

![第 60 页](../pages/02-charged/60.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 61 页](../pages/02-charged/61.png)

![第 62 页](../pages/02-charged/62.png)

![第 63 页](../pages/02-charged/63.png)

![第 64 页](../pages/02-charged/64.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 65 页](../pages/02-charged/65.png)

![第 66 页](../pages/02-charged/66.png)

## KernelAnglesProof

**附录 · JK10 · 联合接触条件与两个核的夹角**

![第 67 页](../pages/02-charged/67.png)

![第 68 页](../pages/02-charged/68.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 69 页](../pages/02-charged/69.png)

![第 70 页](../pages/02-charged/70.png)

![第 71 页](../pages/02-charged/71.png)

![第 72 页](../pages/02-charged/72.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

## Filtration

**附录 · B08 · 固定空穴数下的最低升层人数**

![第 73 页](../pages/02-charged/73.png)

![第 74 页](../pages/02-charged/74.png)

![第 75 页](../pages/02-charged/75.png)

![第 76 页](../pages/02-charged/76.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 77 页](../pages/02-charged/77.png)

## EightCF

**附录 · B09 · 八电子双空穴的升层人数**

![第 78 页](../pages/02-charged/78.png)

![第 79 页](../pages/02-charged/79.png)

## FreeTorusHole

**附录 · G02 · 环面上单个自由准空穴的全部零模**

![第 80 页](../pages/02-charged/80.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 81 页](../pages/02-charged/81.png)

![第 82 页](../pages/02-charged/82.png)

![第 83 页](../pages/02-charged/83.png)

![第 84 页](../pages/02-charged/84.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 85 页](../pages/02-charged/85.png)

## TorusPromotion

**附录 · G03 · 环面第三支的高层构型**

![第 86 页](../pages/02-charged/86.png)

![第 87 页](../pages/02-charged/87.png)

![第 88 页](../pages/02-charged/88.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 89 页](../pages/02-charged/89.png)

![第 90 页](../pages/02-charged/90.png)

![第 91 页](../pages/02-charged/91.png)

## PromotionProof

**附录 · B10 · 单激子的角动量和层号**

![第 92 页](../pages/02-charged/92.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 93 页](../pages/02-charged/93.png)

![第 94 页](../pages/02-charged/94.png)

![第 95 页](../pages/02-charged/95.png)

![第 96 页](../pages/02-charged/96.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 97 页](../pages/02-charged/97.png)

![第 98 页](../pages/02-charged/98.png)

![第 99 页](../pages/02-charged/99.png)

## Characters

**附录 · L01 · 单空穴的四个多重态**

![第 100 页](../pages/02-charged/100.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 101 页](../pages/02-charged/101.png)

![第 102 页](../pages/02-charged/102.png)

![第 103 页](../pages/02-charged/103.png)

![第 104 页](../pages/02-charged/104.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 105 页](../pages/02-charged/105.png)

![第 106 页](../pages/02-charged/106.png)

![第 107 页](../pages/02-charged/107.png)

![第 108 页](../pages/02-charged/108.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 109 页](../pages/02-charged/109.png)

![第 110 页](../pages/02-charged/110.png)

![第 111 页](../pages/02-charged/111.png)

## HoleCharacters

**附录 · L02 · 固定空穴数与多重态**

![第 112 页](../pages/02-charged/112.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 113 页](../pages/02-charged/113.png)

![第 114 页](../pages/02-charged/114.png)

![第 115 页](../pages/02-charged/115.png)

![第 116 页](../pages/02-charged/116.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 117 页](../pages/02-charged/117.png)

![第 118 页](../pages/02-charged/118.png)

![第 119 页](../pages/02-charged/119.png)

![第 120 页](../pages/02-charged/120.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 121 页](../pages/02-charged/121.png)

![第 122 页](../pages/02-charged/122.png)

![第 123 页](../pages/02-charged/123.png)

![第 124 页](../pages/02-charged/124.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

## ParticleProof

**附录 · L03 · 单准粒子的非零投影与零模排除**

![第 125 页](../pages/02-charged/125.png)

![第 126 页](../pages/02-charged/126.png)

![第 127 页](../pages/02-charged/127.png)

## Moments

**附录 · L04 · 单准粒子的谱权重**

![第 128 页](../pages/02-charged/128.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 129 页](../pages/02-charged/129.png)

![第 130 页](../pages/02-charged/130.png)

![第 131 页](../pages/02-charged/131.png)

![第 132 页](../pages/02-charged/132.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 133 页](../pages/02-charged/133.png)

![第 134 页](../pages/02-charged/134.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)
