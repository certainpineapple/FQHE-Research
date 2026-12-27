# 完全投影 Jain 母模型中额外准空穴零模的起源

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

固定 h 个球面空穴，最低分支、两层投影像和完整局域核的维数之比趋于 1 ∶ 2<sup>h</sup> ∶ 3<sup>h</sup>。要张满核，充分大时恰需允许 h 人升出前两层。环面自由单空穴也有第三支，一般形状下只升到 Λ₂ 不够。

[B01](#injection) · [B02](#inversion) · [B03](#singlehole) · [B04](#singleparticle) · [B05](#excitons) · [B06](#smallshells) · [B07](#twoholes) · [F03](#manyholes) · [B08](#filtration) · [B09](#eightcf) · [G02](#freetorushole) · [G03](#toruspromotion) · [C01](#support) · [C02](#locality)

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

正偶数 p，N = 2n+1 ≥ 9，N<sub>φ</sub> = pN+n+1。任意形状及共同电子扭转下，两层投影像有 2N<sub>φ</sub> 维，未钉扎局域核有 3N<sub>φ</sub> 维。允许所有相容的内部扭转与整体磁平移。

**[G03 · 环面单空穴所需的高层构型](#toruspromotion)**

在 G02 的条件下，一人升层至多到 ⌊pN N<sub>φ</sub>/(n+1)⌋ 即可覆盖。除形状参数的离散例外集外，单人只升至 Λ₂ 不能给出两层像外的新零模。

**[C01 · 局域正项的多空穴下界](#support)**

取与磁通无关的最高权线性条件。若相应正项逐项湮灭所有充分大的闭壳，则 n ≥ 4 时双空穴至少有 (9n²−11n+8)/2 个零模。固定空穴数 Nₕ，零模与两层投影像的维数比下极限至少为 (3/2)<sup>Nₕ</sup>。见 (B.44)、(B.57)。

**[C02 · 允许正负抵消时的简并](#locality)**

旋转不变，体数与相对角动量截断固定。除标量外，每个局域矩阵元在固定最高权基下沿同一磁通代数函数分支，不另依赖 N。若所有充分大的闭壳态都是本征态，则充分大时单、双空穴各至少有 3n、(9n²−11n+8)/2 个态同能。此能量未必最低。

</details>

## Vacancies

**自由准空穴的三重计数**

## Promotion

**高层复合费米子的必要人数**

![第 2 页](../pages/02-charged/02.png)

## GeometryChange

**球面与环面的单空穴比较**

![第 3 页](../pages/02-charged/03.png)

## Injection

**附录 · B01 · 两层投影与磁通计数**

## Inversion

**附录 · B02 · 最低 CF 分支的反演**

![第 4 页](../pages/02-charged/04.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 5 页](../pages/02-charged/05.png)

## Support

**附录 · C01 · 两层以外的局域零模**

![第 6 页](../pages/02-charged/06.png)

## Excitons

**附录 · B05 · 额外态的 CF 激子表示**

![第 7 页](../pages/02-charged/07.png)

## SingleHole

**附录 · B03 · 单空穴恰有三个多重态**

![第 8 页](../pages/02-charged/08.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 9 页](../pages/02-charged/09.png)

![第 10 页](../pages/02-charged/10.png)

## SingleParticle

**附录 · B04 · 单准粒子的投影和零模排除**

## SmallShells

**附录 · B06 · 小尺寸的逐自旋计数**

![第 11 页](../pages/02-charged/11.png)

## TwoHoles

**附录 · B07 · 加一磁通的完整零模计数**

![第 12 页](../pages/02-charged/12.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 13 页](../pages/02-charged/13.png)

![第 14 页](../pages/02-charged/14.png)

![第 15 页](../pages/02-charged/15.png)

![第 16 页](../pages/02-charged/16.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 17 页](../pages/02-charged/17.png)

![第 18 页](../pages/02-charged/18.png)

![第 19 页](../pages/02-charged/19.png)

## Locality

**附录 · C02 · 跨磁通的同能空间**

![第 20 页](../pages/02-charged/20.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

## CaseTwoInversion

**附录 · B02 · 2/5 · 加减磁通后的最低 CF 分支**

![第 21 页](../pages/02-charged/21.png)

![第 22 页](../pages/02-charged/22.png)

![第 23 页](../pages/02-charged/23.png)

![第 24 页](../pages/02-charged/24.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

## CaseTwoInjection

**附录 · B01 · 2/5 · 全部两层态的单射性**

![第 25 页](../pages/02-charged/25.png)

## CaseTwoSupport

**附录 · C01 · 2/5 · 闭壳局部支撑与额外零模下界**

![第 26 页](../pages/02-charged/26.png)

![第 27 页](../pages/02-charged/27.png)

![第 28 页](../pages/02-charged/28.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

## CaseTwoSingleHole

**附录 · B03 · 2/5 · 单准空穴的精确分类**

![第 29 页](../pages/02-charged/29.png)

![第 30 页](../pages/02-charged/30.png)

![第 31 页](../pages/02-charged/31.png)

![第 32 页](../pages/02-charged/32.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 33 页](../pages/02-charged/33.png)

## CaseTwoSingleParticle

**附录 · B04 · 2/5 · 单准粒子投影和零模排除**

![第 34 页](../pages/02-charged/34.png)

## CaseTwoExcitons

**附录 · B05 · 2/5 · 两套额外多重态的激子构造**

![第 35 页](../pages/02-charged/35.png)

![第 36 页](../pages/02-charged/36.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 37 页](../pages/02-charged/37.png)

## CaseTwoLocality

**附录 · C02 · 2/5 · 允许正负抵消的固定局域规则**

![第 38 页](../pages/02-charged/38.png)

![第 39 页](../pages/02-charged/39.png)

![第 40 页](../pages/02-charged/40.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

## ManyHoles

**附录 · F03 · 固定空穴数的完整零模计数**

![第 41 页](../pages/02-charged/41.png)

![第 42 页](../pages/02-charged/42.png)

![第 43 页](../pages/02-charged/43.png)

![第 44 页](../pages/02-charged/44.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 45 页](../pages/02-charged/45.png)

![第 46 页](../pages/02-charged/46.png)

![第 47 页](../pages/02-charged/47.png)

![第 48 页](../pages/02-charged/48.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 49 页](../pages/02-charged/49.png)

![第 50 页](../pages/02-charged/50.png)

## Filtration

**附录 · B08 · 固定空穴数下的最低升层人数**

![第 51 页](../pages/02-charged/51.png)

![第 52 页](../pages/02-charged/52.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 53 页](../pages/02-charged/53.png)

![第 54 页](../pages/02-charged/54.png)

![第 55 页](../pages/02-charged/55.png)

## EightCF

**附录 · B09 · 八电子双空穴的升层人数**

![第 56 页](../pages/02-charged/56.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 57 页](../pages/02-charged/57.png)

## FreeTorusHole

**附录 · G02 · 环面上单个自由准空穴的全部零模**

![第 58 页](../pages/02-charged/58.png)

![第 59 页](../pages/02-charged/59.png)

![第 60 页](../pages/02-charged/60.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 61 页](../pages/02-charged/61.png)

![第 62 页](../pages/02-charged/62.png)

## TorusPromotion

**附录 · G03 · 环面第三支的高层构型**

![第 63 页](../pages/02-charged/63.png)

![第 64 页](../pages/02-charged/64.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 65 页](../pages/02-charged/65.png)

![第 66 页](../pages/02-charged/66.png)

![第 67 页](../pages/02-charged/67.png)

![第 68 页](../pages/02-charged/68.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)

![第 69 页](../pages/02-charged/69.png)

![第 70 页](../pages/02-charged/70.png)

[Overview](../README.md) · [English](02-charged.en.md) · [PDF](../pdf/02-charged.pdf) · [LaTeX](02-charged/zh.tex) · [Index](../RESULTS.md)
