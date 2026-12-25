# FQHE Research · 分数量子霍尔研究

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

[Overview](#overview) · [结果索引 / Results](#results) · [文献 / Sources](CITATIONS.md) · [核验 / Verification](VERIFICATION.md) · [贡献 / Contributions](AI_CONTRIBUTIONS.md)

## Overview

**三篇研究稿，十五项结果。** 第一篇给出完全投影的两层 Jain 态的母哈密顿量。第二篇在同一模型中改变粒子数和磁通，区分 CF 占据计数与电子零模计数。第三篇从含两个电子朗道能级的模型出发，分析消去高能级后保留的零模和产生的长程效应。

| 研究稿 · Manuscript | 在线阅读 | 下载 |
|---|---|---|
| **I**　两层 Jain 序列的精确六体母哈密顿量 | [正文](papers/01-jain.md) · [哈密顿量](papers/01-jain.md#parent) | [PDF](pdf/01-jain.pdf) |
| **II**　完全投影 Jain 态的带电激发与局域约束 | [正文](papers/02-charged.md) · [局域性假设](papers/02-charged.md#locality) | [PDF](pdf/02-charged.pdf) |
| **III**　高朗道能级消元与五体赝势的长程尾部 | [正文](papers/03-schur.md) · [非局域性检验](papers/03-schur.md#sphere) | [PDF](pdf/03-schur.pdf) |

The three papers study exact projection on the sphere. [I](papers/01-jain.md) constructs a parent interaction for the positive-effective-field two-level Jain sequence. [II](papers/02-charged.md) distinguishes the lowest composite-fermion configurations from the larger zero-mode space at filling 2/5. [III](papers/03-schur.md) derives a second parent by static elimination and quantifies the resulting loss of locality. The proofs are in Chinese. Each manuscript includes an English abstract.

### I　闭壳层 · Closed shells

取 $`N=2n\ge4`$，$`p`$ 为正整数。将两层满壳行列式乘以 $`p`$ 次 Jastrow 因子后，对整个乘积作 LLL 正交投影。偶数 $`p`$ 对应费米子，奇数 $`p`$ 对应玻色子。目标磁通为 $`N_\phi=p(N-1)+n-2`$。

```math
\nu=\frac{2}{2p+1},\qquad
\dim\ker H_0=\left\lfloor\frac{N+2}{4}\right\rfloor,\qquad
\ker H=\mathbb C\Psi_p .
```

二至五体重合约束留下全部候选态。六体项在 $`m=15p+3`$ 中只排斥一个多重态。直接查模型可按式 (12)、(16)、(22)、(24) 阅读。需要理解六体方向的来源时，从 [参数曲线](papers/01-jain.md#geometry) 开始。

### II　离开闭壳 · Charged sectors

以下取费米 $`2/5`$。固定 $`N=2n`$ 加一个磁通得到两个 CF 空穴。在固定局域正项的假设下，$`n\ge4`$ 时有

```math
\underbrace{\binom{n+2}{2}}_{\text{lowest CF branch}}
<
\underbrace{\binom{2n+2}{2}}_{\text{full two-level image}}
<
\underbrace{\binom{2n+2}{2}+4n-8}_{\text{lower bound on zero modes}} .
```

最后一个数是下界。单个空穴则须从同一闭壳加一个电子和三个磁通。对第一篇的六体模型，这个扇区可以完整分类。允许局域项之间相互抵消时，见 [C02 的附加假设](papers/02-charged.md#locality)。

### III　消元的代价 · Static elimination

把全部电子投影到 LLL 的算符记作 $`P`$。静态 Schur 补 $`S`$ 满足 $`\ker S=P\ker H_{\rm TK}`$。全体系消元允许两个相距无限远的电子簇仍然影响彼此的能量。五体检验给出

```math
\delta=\frac{54130344250743}{935358180945625}=0.0578712469\ldots
```

球面检验固定五个电子并增加磁通。这里的常数度量远距离能量不可加性，不代表固定填充下的激发能隙。

## Results

编号标识结论。点击编号直接进入相应推导。每篇内的章节和公式按局部编号引用。

| 编号 | 结论 | 范围 |
|---|---|---|
| [A01](papers/01-jain.md#parent) | 六体母哈密顿量，唯一性与最密性 | 全部正整数 $`p`$，$`n\ge2`$ |
| [A02](papers/01-jain.md#clustering) | 聚类约束的核、维数和生成族 | 目标磁通，包含所有总角动量扇区 |
| [A03](papers/01-jain.md#geometry) | 尖点曲线与[六体选择泛函](papers/01-jain.md#functional) | 使用参数族在电子多项式中的具体实现 |
| [A04](papers/01-jain.md#transfer) | 传递矩阵与指定 Slater 振幅 | 一般参数的段公式见式 (8)，二维矩阵取 $`p=2`$ |
| [B01](papers/02-charged.md#injection) | 两层 CF 投影的单射性 | 加 $`d`$ 个磁通，$`n\ge d+2`$ |
| [B02](papers/02-charged.md#inversion) | 最低 CF 构型的反演 | 加减一个磁通，$`n\ge3`$ |
| [B03](papers/02-charged.md#singlehole) | 单空穴的三个多重态，共 $`3n`$ 维 | 六体模型，$`2n+1`$ 个电子，$`n\ge4`$ |
| [B04](papers/02-charged.md#singleparticle) | 单准粒子投影非零与零模排除 | 零模排除在此取 $`n\ge4`$ |
| [B05](papers/02-charged.md#excitons) | 额外两套多重态的 CF 激子构造 | 双空穴，$`n\ge4`$ |
| [C01](papers/02-charged.md#support) | 局域正项强制的额外零模下界 | 固定局域条件，所有充分大的闭壳 |
| [C02](papers/02-charged.md#locality) | 允许正负抵消时的简并障碍 | 固定体数与相对角动量截断，跨磁通采用同一代数分支 |
| [D01](papers/03-schur.md#elimination) | TK 模型的静态消元 | 两条简并电子朗道能级 |
| [D02](papers/03-schur.md#kernel) | Schur 补的零模等于原零模的投影像 | 有限维正半定算符 |
| [D03](papers/03-schur.md#sphere) | 南北极电子簇的混合能量差 | 固定五电子的球面极限 |
| [D04](papers/03-schur.md#plane) | 不可约五体赝势的谱宽下界 | 平面 $`V_1=1`$，每个 $`m\ge200`$ |

ChatGPT 实质参与研究与写作。各项证明及其假设见正文，复算程序覆盖的具体步骤见 [Verification](VERIFICATION.md)。