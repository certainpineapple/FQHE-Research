# 高层 Jain 态的投影与局域母哈密顿量

[Overview](../README.md) · [English](jk-higher.en.md) · [PDF](../pdf/jk-higher.pdf) · [LaTeX](jk-higher/zh.tex) · [Index](../RESULTS.md)

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

3/7 的三态共同模型可用一条局域方向选态。单独选出 JK 时，在逐组半正定、统一有限截止的旋转标量模型中，覆盖所有充分大闭壳至少需要十体。3/13 的指定路径上至多九体足够。4/9 则有指数多零模阻碍低体选态。

[Technical supplement · 技术附录](../supplement/README.md) · [Review scope · 审查范围](../supplement/REVIEW.md)

[Jain–Kamilla and hard-core projection · 投影方法与母模型](../JK.md)

证明入口　[JK12](#paths) · [JK13](#threebranches) · [JK14](#tenbody) · [JK15](#tenbody) · [JK16](#arcparents) · [JK17](#polecriterion) · [JK18](#nonagon)

<details><summary>精确命题、适用范围与证明入口</summary>

**[JK12 · 3/7 的离散投影与连续路径](#vortexrules)** · [证明](#paths)

球面 3/7 闭壳 N=3n≥9，N<sub>φ</sub>=7n−5。限定每对电子的共享幂、私有幂相同，采用文中的归一延拓。有限复参数中恰有 JK、完全投影和单幂 HC 三个无极点解。允许两份涡旋独立位移后，一条实解析路径穿过三态，中间会离开三态的线性张成空间。逐电子把中间朗道能级截到第一激发级还给出线性独立的第四态。

**[JK13 · 3/7 三态共同核与单方向选态](#commonspan)** · [证明](#threebranches)

球面 3/7 有最高十九体、截止 374 的逐组正项模型，最密核恰为三态张成。N≥12 时用一条六体 M=26 方向任选其一，首个闭壳用五体 M=18。充分大壳上，固定有限体数和截止的逐组正项若湮灭三态的叠加，就分别湮灭每个参与分支。

**[JK14 · 3/7 JK 的十体最小性](#minimumorder)** · [证明](#tenbody)

球面 3/7 闭壳 N=3n。同体数各组取相同的旋转不变半正定项，各体的相对角动量截止固定有限。要在每个充分大闭壳唯一最密地选出 JK，最低需要十体。九体 M≤76 的指定约束加一条十体 M=93 方向足够。只用九体及以下且保持 JK 零能的模型在无穷多个闭壳上都保留另一条单态。对文中另一个指定的纯九体 M≤77 模型，n≥50 时，n 除以 3 余 1 则有两个零模，其余只有一个。

**[JK15 · 3/7 两种投影的十体切换](#endpointswitch)** · [证明](#tenbody)

球面 3/7 闭壳 N=3n≥12。在指定的四至十体共同项上，两端各加一条十体 M=95 的完整多重态投影，分别唯一最密地选出 JK 和完全投影。若同体数各组取相同的旋转不变半正定项、各体截止固定有限、共同项与选态项合计最高十体且十体截止不超过 95，要求在所有充分大闭壳上给两端各加同一档的一条方向并分别得到唯一零模，则只能选十体 M=95 档。两态的六体 M=26 支撑线夹角趋于约 1.999523°。夹角本身不能推出正的交叉能量密度下界或指数正交。

**[JK16 · 3/13 的连续九体母模型](#continuouscontrol)** · [证明](#arcparents)

球面 3/13 闭壳 N=3n≥9。统一幂延拓给出二维正则射影像。连接完全投影和 JK 的两条指定弧上存在连续的至多九体唯一最密母模型，文中六体 M=56 振幅比除以 −12 后沿每条弧分别从 17/13 严格增至 8/5。弧外单幂 HC 另有至多十体的唯一零模构造。纯共享幂趋于无穷不再得到 JK。

**[JK17 · 满层数与投影族的维数](#regularity)** · [证明](#polecriterion)

球面 ν=ℓ/(ℓp+1)，固定 ℓ≥3 与正偶 p。限于统一共享幂与私有幂的指定实延拓，在充分大闭壳上，p&lt;2(ℓ−1) 时无极点非零态只有有限个候选，p≥2(ℓ−1) 时射影像为二维。ℓ=4 时，p=2、4 分别恰有三、八条正则射线。

**[JK18 · 4/9 的指数多竞争零模](#fourlevels)** · [证明](#nonagon)

球面 4/9 的充分大闭壳上，若相同体数各组用相同旋转正项，八体及以下截止任意固定有限，九体仅取 M≤71，且无更高体项，保留 JK 零能就留下指数多零模。一条九体 M=72 方向可以排除证明所构造的竞争族。九体能否单独选出唯一 JK 零模仍未确定。

</details>

## Shells

**闭壳、投影次序和电子相互作用**

![第 2 页](../pages/jk-higher/02.png)

## VortexRules

**JK12 · 三点离散与穿过三态的路径**

![第 3 页](../pages/jk-higher/03.png)

## CommonSpan

**JK13 · 三态共同核与混合态的选态限制**

![第 4 页](../pages/jk-higher/04.png)

[Overview](../README.md) · [English](jk-higher.en.md) · [PDF](../pdf/jk-higher.pdf) · [LaTeX](jk-higher/zh.tex) · [Index](../RESULTS.md)

## MinimumOrder

**JK14 · 单独选出三层 JK 态的最小体数**

## EndpointSwitch

**JK15 · 在 JK 与完全投影之间切换**

![第 5 页](../pages/jk-higher/05.png)

## ContinuousControl

**JK16 · 四份涡旋下的连续母模型**

![第 6 页](../pages/jk-higher/06.png)

## Regularity

**JK17 · 满层数与正则参数的维数**

## FourLevels

**JK18 · 四层 JK 态与指数多的竞争零模**

![第 7 页](../pages/jk-higher/07.png)

## Reduction

**球面投影和参数的反解**

![第 8 页](../pages/jk-higher/08.png)

[Overview](../README.md) · [English](jk-higher.en.md) · [PDF](../pdf/jk-higher.pdf) · [LaTeX](jk-higher/zh.tex) · [Index](../RESULTS.md)

![第 9 页](../pages/jk-higher/09.png)

## Paths

**两份涡旋的微分与正则路径**

![第 10 页](../pages/jk-higher/10.png)

![第 11 页](../pages/jk-higher/11.png)

## LevelCutoff

**逐粒子截断与第四个电子态**

![第 12 页](../pages/jk-higher/12.png)

[Overview](../README.md) · [English](jk-higher.en.md) · [PDF](../pdf/jk-higher.pdf) · [LaTeX](jk-higher/zh.tex) · [Index](../RESULTS.md)

![第 13 页](../pages/jk-higher/13.png)

## PositiveTerms

**电子正项与辅助整数的共同磁通**

![第 14 页](../pages/jk-higher/14.png)

![第 15 页](../pages/jk-higher/15.png)

## ThreeBranches

**三态共同核的构造与单方向选态**

![第 16 页](../pages/jk-higher/16.png)

[Overview](../README.md) · [English](jk-higher.en.md) · [PDF](../pdf/jk-higher.pdf) · [LaTeX](jk-higher/zh.tex) · [Index](../RESULTS.md)

![第 17 页](../pages/jk-higher/17.png)

![第 18 页](../pages/jk-higher/18.png)

![第 19 页](../pages/jk-higher/19.png)

![第 20 页](../pages/jk-higher/20.png)

[Overview](../README.md) · [English](jk-higher.en.md) · [PDF](../pdf/jk-higher.pdf) · [LaTeX](jk-higher/zh.tex) · [Index](../RESULTS.md)

![第 21 页](../pages/jk-higher/21.png)

![第 22 页](../pages/jk-higher/22.png)

## ArcParents

**四份涡旋下九体模型的适用域**

![第 23 页](../pages/jk-higher/23.png)

![第 24 页](../pages/jk-higher/24.png)

[Overview](../README.md) · [English](jk-higher.en.md) · [PDF](../pdf/jk-higher.pdf) · [LaTeX](jk-higher/zh.tex) · [Index](../RESULTS.md)

![第 25 页](../pages/jk-higher/25.png)

![第 26 页](../pages/jk-higher/26.png)

![第 27 页](../pages/jk-higher/27.png)

![第 28 页](../pages/jk-higher/28.png)

[Overview](../README.md) · [English](jk-higher.en.md) · [PDF](../pdf/jk-higher.pdf) · [LaTeX](jk-higher/zh.tex) · [Index](../RESULTS.md)

![第 29 页](../pages/jk-higher/29.png)

## LocalSupport

**从球面投影到真实局域支撑**

![第 30 页](../pages/jk-higher/30.png)

![第 31 页](../pages/jk-higher/31.png)

## ExtraSinglet

**三层九体项遗漏的单态**

![第 32 页](../pages/jk-higher/32.png)

[Overview](../README.md) · [English](jk-higher.en.md) · [PDF](../pdf/jk-higher.pdf) · [LaTeX](jk-higher/zh.tex) · [Index](../RESULTS.md)

![第 33 页](../pages/jk-higher/33.png)

![第 34 页](../pages/jk-higher/34.png)

## TenBody

**十体模型中的合并、恢复与选态**

![第 35 页](../pages/jk-higher/35.png)

![第 36 页](../pages/jk-higher/36.png)

[Overview](../README.md) · [English](jk-higher.en.md) · [PDF](../pdf/jk-higher.pdf) · [LaTeX](jk-higher/zh.tex) · [Index](../RESULTS.md)

![第 37 页](../pages/jk-higher/37.png)

![第 38 页](../pages/jk-higher/38.png)

![第 39 页](../pages/jk-higher/39.png)

![第 40 页](../pages/jk-higher/40.png)

[Overview](../README.md) · [English](jk-higher.en.md) · [PDF](../pdf/jk-higher.pdf) · [LaTeX](jk-higher/zh.tex) · [Index](../RESULTS.md)

![第 41 页](../pages/jk-higher/41.png)

![第 42 页](../pages/jk-higher/42.png)

![第 43 页](../pages/jk-higher/43.png)

![第 44 页](../pages/jk-higher/44.png)

[Overview](../README.md) · [English](jk-higher.en.md) · [PDF](../pdf/jk-higher.pdf) · [LaTeX](jk-higher/zh.tex) · [Index](../RESULTS.md)

![第 45 页](../pages/jk-higher/45.png)

![第 46 页](../pages/jk-higher/46.png)

![第 47 页](../pages/jk-higher/47.png)

![第 48 页](../pages/jk-higher/48.png)

[Overview](../README.md) · [English](jk-higher.en.md) · [PDF](../pdf/jk-higher.pdf) · [LaTeX](jk-higher/zh.tex) · [Index](../RESULTS.md)

![第 49 页](../pages/jk-higher/49.png)

![第 50 页](../pages/jk-higher/50.png)

![第 51 页](../pages/jk-higher/51.png)

![第 52 页](../pages/jk-higher/52.png)

[Overview](../README.md) · [English](jk-higher.en.md) · [PDF](../pdf/jk-higher.pdf) · [LaTeX](jk-higher/zh.tex) · [Index](../RESULTS.md)

## ContactAngle

**六体支撑线与物理度量**

## NineBodyCount

**单用九体时的精确计数**

![第 53 页](../pages/jk-higher/53.png)

![第 54 页](../pages/jk-higher/54.png)

![第 55 页](../pages/jk-higher/55.png)

![第 56 页](../pages/jk-higher/56.png)

[Overview](../README.md) · [English](jk-higher.en.md) · [PDF](../pdf/jk-higher.pdf) · [LaTeX](jk-higher/zh.tex) · [Index](../RESULTS.md)

![第 57 页](../pages/jk-higher/57.png)

## PoleCriterion

**任意层的两体极点和电子射线**

![第 58 页](../pages/jk-higher/58.png)

![第 59 页](../pages/jk-higher/59.png)

![第 60 页](../pages/jk-higher/60.png)

[Overview](../README.md) · [English](jk-higher.en.md) · [PDF](../pdf/jk-higher.pdf) · [LaTeX](jk-higher/zh.tex) · [Index](../RESULTS.md)

## Nonagon

**四层 JK 的九体下界**

![第 61 页](../pages/jk-higher/61.png)

![第 62 页](../pages/jk-higher/62.png)

![第 63 页](../pages/jk-higher/63.png)

[Overview](../README.md) · [English](jk-higher.en.md) · [PDF](../pdf/jk-higher.pdf) · [LaTeX](jk-higher/zh.tex) · [Index](../RESULTS.md)
