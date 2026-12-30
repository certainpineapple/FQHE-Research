# 两层 Jain 态的投影、局域母哈密顿量与复合费米子激发

[Overview](../README.md) · [English](jk-two.en.md) · [PDF](../pdf/jk-two.pdf) · [LaTeX](jk-two/zh.tex) · [Index](../RESULTS.md)

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

对 ν=2/(2p+1) 的正向费米序列，共用二至五体约束，只改变一个六体方向就能分别选出 JK、完全投影和单幂 HC 态。两两重叠振幅随系统大小指数衰减。用 JK 构型逼近完全投影态并保持固定正重叠，需要同时提升与粒子数同阶的复合费米子。

[Technical supplement · 技术附录](../supplement/README.md) · [Review scope · 审查范围](../supplement/REVIEW.md)

[Jain–Kamilla and hard-core projection · 投影方法与母模型](../JK.md)

证明入口　[JK01](#projectionproof) · [JK02](#parentproof) · [JK03](#supportproof) · [JK04](#reductionproof) · [JK05](#energyproof) · [JK06](#pairproof) · [JK07](#costproof) · [JK08](#densityproof)

<details><summary>精确命题、适用范围与证明入口</summary>

**[JK01 · 从 JK 到单幂硬核投影](#microscopic)** · [证明](#projectionproof)

球面两层闭壳 N=2n≥6，p 为正偶数，极限填充率 2/(2p+1)。令 Φ₂ 为满两层行列式，Δ 为一份差积。对正整数 q，把 Φ₂Δ<sup>q</sup> 投影到磁通 q(N−1)+n−2 的最低朗道能级，再乘 Δ<sup>p−q</sup>。q&gt;p 时整除。写 t=3+1/q，固定 N 取 q→∞ 得 JK，q=p 得完全投影，q=1 得单幂硬核投影（HC）。HC 在二体 M=p−1 有非零权重。

**[JK02 · 逐点改变一个六体多重态选出曲线上各态](#parent)** · [证明](#parentproof)

JK01 所述两层球面闭壳取 N<sub>φ</sub>=p(N−1)+n−2。二至五体约束共同留下 ⌊(n+1)/2⌋ 个单态。改变六体 M=15p+3 内一个完整多重态的受罚方向，对每个 3≤t≤4 都有唯一最密零模。该方向由球面物理内积及最高权投影确定。

**[JK03 · 支撑相同的范围与六体最小性](#support)** · [证明](#supportproof)

固定正偶 p。充分大的两层球面闭壳上，JK 与完全投影在二至五体任一固定短程窗口中支撑相同。在固定最高体数、统一有限截止且同体数各组作用同一旋转标量的模型中，沿无界闭壳序列非简并选出任一态最少需要六体、截止 15p+3，允许正负相消。2/5 的两条受罚方向在低体允许空间中的平面极限夹角约 2.096544°。最小体数下界未推广到 HC。

**[JK04 · 保持全部零模的最少赝势方向](#reduction)** · [证明](#reductionproof)

对 JK02 的 3≤t≤4 模型，要求每个磁通下各粒子数共用旋转标量清单并在全部磁通和人数上等核。扣除常数项后，以各重数块秩之和计，最小统一上限为 p/2+3。2/5 仅需 (k,M)=(3,3)、(4,10)、(5,20)、(6,33) 各一条指定方向。相同的零模空间不固定正能谱。

**[JK05 · 局域能量代价与指数正交](#orthogonality)** · [证明](#energyproof)

固定正偶 p 和低体正耦合，采用文中固定的 Taylor 强度或每个无序六人组固定正耦合的完整多重态投影。充分大闭壳上，s,t∈[3,4] 时，态 t 在模型 s 中的每电子能量与 (s−t)² 双向可比。测量六体项得到不超过 aN(s−t)² 的概率至多 exp[−bN(s−t)²]，两归一化态的重叠振幅至多 exp[−cN(s−t)²]。a,b,c 为独立于 N,s,t 的正常数。证明无需一致能隙。

**[JK06 · 双 CF 激发的精确指数表示](#pairs)** · [证明](#pairproof)

在 JK01 的闭壳上，若 n≥p/2+2，一个纯双激发算符 T₂ 给出 Y(t) ∝ 𝒥 exp[(t−3)T₂] Φ₂，其中 𝒥 为 JK 映射。开壳时固定 N、p=2r 和有效磁通 d，要求 N≥6、N≤2d+4、r≤d≤r(N−2)−3。所有低两层输入可共用一个 T₂ 来实现完全投影。令 γ<sub>q</sub>=(d+2)q/[q(N−1)+d+2]。先按 Λ₁ 占据数 j 乘以 (γ<sub>p</sub>/γ<sub>r</sub>)<sup>j</sup>，再依次施加 exp(T₂/p) 和 JK 映射。

**[JK07 · 跨投影展开需要提升的 CF 人数](#cost)** · [证明](#costproof)

两层闭壳固定正偶 p，N≥6。用 JK 构型精确展开完全投影或 HC 态，最少须允许 2⌊(N−2)/4⌋ 人同时升层，总升层数最小截止为 Θ(N²)。在 JK 与完全投影之间，固定一端为满壳真空，另一端允许投影构型的任意线性组合。达到固定重叠振幅下限 0&lt;ε≤1 的同时升层人数截止在两个方向均为 Θ(N)。

**[JK08 · 电子密度波所需的 JK 激子数](#density)** · [证明](#densityproof)

球面 2/5 JK 闭壳 N≥10，非零 Girvin–MacDonald–Platzman 密度波的精确表示在 L=2 最少需要两个 JK 激子，在 3≤L≤N<sub>φ</sub> 最少需要三个。对 N≥6，允许带内叠加时，缺陷增量 1 和 2 可给出相同的四极单激子电子射线。四极单激子空间内每个磁分量的三体 M=3 接触项秩一，完整四体 M=10 接触项在其一维核上严格为正。

</details>

## Microscopic

**JK01 · 投影次序与两电子接触**

![第 2 页](../pages/jk-two/02.png)

## Parent

**JK02 · 用一个六体多重态选出唯一最密零模**

![第 3 页](../pages/jk-two/03.png)

## Support

**JK03 · 局域支撑、夹角和最小体数**

![第 4 页](../pages/jk-two/04.png)

[Overview](../README.md) · [English](jk-two.en.md) · [PDF](../pdf/jk-two.pdf) · [LaTeX](jk-two/zh.tex) · [Index](../RESULTS.md)

## Reduction

**JK04 · 全粒子数和全磁通的等核模型**

## Orthogonality

**JK05 · 正交所需的局域概率估计**

![第 5 页](../pages/jk-two/05.png)

## Pairs

**JK06 · 在投影前提升一对复合费米子**

![第 6 页](../pages/jk-two/06.png)

## Cost

**JK07 · 同时升层的人数与总升层数**

![第 7 页](../pages/jk-two/07.png)

## Density

**JK08 · 电子密度波和四极单激子**

![第 8 页](../pages/jk-two/08.png)

[Overview](../README.md) · [English](jk-two.en.md) · [PDF](../pdf/jk-two.pdf) · [LaTeX](jk-two/zh.tex) · [Index](../RESULTS.md)

![第 9 页](../pages/jk-two/09.png)

## ProjectionProof

**附录 A　球面投影、配对与两行递推**

![第 10 页](../pages/jk-two/10.png)

![第 11 页](../pages/jk-two/11.png)

## ParentProof

**附录 B　从最高权对偶到全空间唯一性**

![第 12 页](../pages/jk-two/12.png)

[Overview](../README.md) · [English](jk-two.en.md) · [PDF](../pdf/jk-two.pdf) · [LaTeX](jk-two/zh.tex) · [Index](../RESULTS.md)

![第 13 页](../pages/jk-two/13.png)

![第 14 页](../pages/jk-two/14.png)

![第 15 页](../pages/jk-two/15.png)

## SupportProof

**附录 C　闭壳的局域支撑与带符号的相互作用**

![第 16 页](../pages/jk-two/16.png)

[Overview](../README.md) · [English](jk-two.en.md) · [PDF](../pdf/jk-two.pdf) · [LaTeX](jk-two/zh.tex) · [Index](../RESULTS.md)

![第 17 页](../pages/jk-two/17.png)

![第 18 页](../pages/jk-two/18.png)

![第 19 页](../pages/jk-two/19.png)

![第 20 页](../pages/jk-two/20.png)

[Overview](../README.md) · [English](jk-two.en.md) · [PDF](../pdf/jk-two.pdf) · [LaTeX](jk-two/zh.tex) · [Index](../RESULTS.md)

![第 21 页](../pages/jk-two/21.png)

![第 22 页](../pages/jk-two/22.png)

![第 23 页](../pages/jk-two/23.png)

![第 24 页](../pages/jk-two/24.png)

[Overview](../README.md) · [English](jk-two.en.md) · [PDF](../pdf/jk-two.pdf) · [LaTeX](jk-two/zh.tex) · [Index](../RESULTS.md)

![第 25 页](../pages/jk-two/25.png)

## ReductionProof

**附录 D　复现完整零核的最少方向数**

![第 26 页](../pages/jk-two/26.png)

## EnergyProof

**附录 E　接触强度、短虚时和谱概率**

![第 27 页](../pages/jk-two/27.png)

![第 28 页](../pages/jk-two/28.png)

[Overview](../README.md) · [English](jk-two.en.md) · [PDF](../pdf/jk-two.pdf) · [LaTeX](jk-two/zh.tex) · [Index](../RESULTS.md)

![第 29 页](../pages/jk-two/29.png)

![第 30 页](../pages/jk-two/30.png)

![第 31 页](../pages/jk-two/31.png)

## PairProof

**附录 F　纯双激发算符的构造**

![第 32 页](../pages/jk-two/32.png)

[Overview](../README.md) · [English](jk-two.en.md) · [PDF](../pdf/jk-two.pdf) · [LaTeX](jk-two/zh.tex) · [Index](../RESULTS.md)

![第 33 页](../pages/jk-two/33.png)

## CostProof

**附录 G　精确展开与固定重叠的截断**

![第 34 页](../pages/jk-two/34.png)

![第 35 页](../pages/jk-two/35.png)

![第 36 页](../pages/jk-two/36.png)

[Overview](../README.md) · [English](jk-two.en.md) · [PDF](../pdf/jk-two.pdf) · [LaTeX](jk-two/zh.tex) · [Index](../RESULTS.md)

## DensityProof

**附录 H　四极接触与密度波的最少激子数**

![第 37 页](../pages/jk-two/37.png)

![第 38 页](../pages/jk-two/38.png)

![第 39 页](../pages/jk-two/39.png)

![第 40 页](../pages/jk-two/40.png)

[Overview](../README.md) · [English](jk-two.en.md) · [PDF](../pdf/jk-two.pdf) · [LaTeX](jk-two/zh.tex) · [Index](../RESULTS.md)

![第 41 页](../pages/jk-two/41.png)

## Literature

**参考文献**

![第 42 页](../pages/jk-two/42.png)

[Overview](../README.md) · [English](jk-two.en.md) · [PDF](../pdf/jk-two.pdf) · [LaTeX](jk-two/zh.tex) · [Index](../RESULTS.md)
