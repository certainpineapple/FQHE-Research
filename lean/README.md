# Lean 4 · Fractional quantum Hall states · 分数量子霍尔态

[Overview](../README.md) · [Statements and sources · 命题与源码](COVERAGE.md) · [Audit.lean](Audit.lean)

**28 / 94** · The 13 additions are A07, A09, B03, B05, B06, C01, C02, D02, D03, E02, E03, E05 and H04. All 28 results retain their original physical scope. [I05](COVERAGE.md) still assumes the ranks at zero twist. [JK01–JK18](../JK.md) are outside the Lean audit.

**完整覆盖 28 / 94 项**。本批新增 A07、A09、B03、B05、B06、C01、C02、D02、D03、E02、E03、E05、H04，按各编号原有物理范围验收。[I05](COVERAGE.md) 仍需给定零扭转下的秩。[JK01–JK18](../JK.md) 未纳入本次 Lean 审计。

| ID | Result · 结论 | Import · 入口 |
|---|---|---|
| [A01](COVERAGE.md#a01) | Unique densest zero mode · 唯一最密零模 | [FQHEResearch.Results.A01](FQHEResearch/Results/A01.lean) |
| [A02](COVERAGE.md#a02) | Full clustering kernel · 聚类约束的完整核 | [FQHEResearch.Results.A02](FQHEResearch/Results/A02.lean) |
| [A03](COVERAGE.md#a03) | Rank of the six-body constraint · 六体条件的秩 | [FQHEResearch.Results.A03](FQHEResearch/Results/A03.lean) |
| [A04](COVERAGE.md#a04) | Selected amplitudes · 指定构型的振幅 | [FQHEResearch.Results.A04](FQHEResearch/Results/A04.lean) |
| [A05](COVERAGE.md#a05) | Six-body minimality at fixed cutoff · 固定截断下六体最小性 | [FQHEResearch.Results.A05](FQHEResearch/Results/A05.lean) |
| [A06](COVERAGE.md#a06) | Minimum equal-kernel list · 等核模型的最少项数 | [FQHEResearch.Results.A06](FQHEResearch/Results/A06.lean) |
| [A07](COVERAGE.md#a07) | Explicit local contact operators · 显式局域接触算符 | [FQHEResearch.Results.A07](FQHEResearch/Results/A07.lean) |
| [A08](COVERAGE.md#a08) | Singlets squeezed from the Jain root · Jain 根构型下的受挤压单态 | [FQHEResearch.Results.A08](FQHEResearch/Results/A08.lean) |
| [A09](COVERAGE.md#a09) | Rotational averaging at fixed total degree · 固定总次数的旋转平均 | [FQHEResearch.Results.A09](FQHEResearch/Results/A09.lean) |
| [A10](COVERAGE.md#a10) | Six-body minimality for growing cutoffs · 增长截断下的六体最小性 | [FQHEResearch.Results.A10](FQHEResearch/Results/A10.lean) |
| [B01](COVERAGE.md#b01) | Injectivity on two levels · 两层投影的单射性 | [FQHEResearch.Results.B01](FQHEResearch/Results/B01.lean) |
| [B02](COVERAGE.md#b02) | Inverting the lowest CF branches · 最低 CF 分支的反演 | [FQHEResearch.Results.B02](FQHEResearch/Results/B02.lean) |
| [B03](COVERAGE.md#b03) | Complete single-hole kernel · 单准空穴的全部零模 | [FQHEResearch.Results.B03](FQHEResearch/Results/B03.lean) |
| [B04](COVERAGE.md#b04) | No single-quasiparticle zero mode · 单准粒子扇区无零模 | [FQHEResearch.Results.B04](FQHEResearch/Results/B04.lean) |
| [B05](COVERAGE.md#b05) | Two extra exciton branches · 两条额外激子支 | [FQHEResearch.Results.B05](FQHEResearch/Results/B05.lean) |
| [B06](COVERAGE.md#b06) | Exact counts at small sizes · 小尺寸的逐自旋计数 | [FQHEResearch.Results.B06](FQHEResearch/Results/B06.lean) |
| [C01](COVERAGE.md#c01) | Many-hole bound for positive terms · 局域正项的多空穴下界 | [FQHEResearch.Results.C01](FQHEResearch/Results/C01.lean) |
| [C02](COVERAGE.md#c02) | Degeneracy with signed terms · 允许正负抵消时的简并 | [FQHEResearch.Results.C02](FQHEResearch/Results/C02.lean) |
| [D01](COVERAGE.md#d01) | Static effective operator · 静态有效算符 | [FQHEResearch.Results.D01](FQHEResearch/Results/D01.lean) |
| [D02](COVERAGE.md#d02) | Exact kernel after elimination · 消元后的精确零模 | [FQHEResearch.Results.D02](FQHEResearch/Results/D02.lean) |
| [D03](COVERAGE.md#d03) | Nonadditivity at infinite separation · 无限远仍有能量差 | [FQHEResearch.Results.D03](FQHEResearch/Results/D03.lean) |
| [E01](COVERAGE.md#e01) | Finite orbital counting bound · 有限轨道计数上界 | [FQHEResearch.Results.E01](FQHEResearch/Results/E01.lean) |
| [E02](COVERAGE.md#e02) | Exact counting at bosonic 1/2 · 玻色 1/2 的等号 | [FQHEResearch.Results.E02](FQHEResearch/Results/E02.lean) |
| [E03](COVERAGE.md#e03) | Exact counting at fermionic 1/3 · 费米 1/3 的等号 | [FQHEResearch.Results.E03](FQHEResearch/Results/E03.lean) |
| [E04](COVERAGE.md#e04) | Polar orbital ranks at odd Laughlin denominators · 奇分母 Laughlin 态的极区轨道纠缠秩 | [FQHEResearch.Results.E04](FQHEResearch/Results/E04.lean) |
| [E05](COVERAGE.md#e05) | Minimum interaction order for the orbital support · 选出轨道纠缠支撑的最低相互作用体数 | [FQHEResearch.Results.E05](FQHEResearch/Results/E05.lean) |
| [H01](COVERAGE.md#h01) | Six-body direction and spherical closed-shell degeneracy · 六体方向与球面闭壳简并 | [FQHEResearch.Results.H01](FQHEResearch/Results/H01.lean) |
| [H04](COVERAGE.md#h04) | Four- and seven-body selection · 四体和七体接触选支 | [FQHEResearch.Results.H04](FQHEResearch/Results/H04.lean) |

## Build and check · 编译与核验

With Elan installed, run the following from the repository root. The project pins Lean 4.19.0 and its dependencies in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

安装 Elan 后，在仓库根目录执行以下命令。首次构建时下载锁定版本的依赖和 Mathlib 缓存。

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The [default module](FQHEResearch.lean) imports all 28 results. The separate audit resolves the 668 exported declarations and checks their transitive axiom dependencies along with those of every imported project theorem, including private lemmas. It rejects `sorryAx` and any axiom outside `propext`, `Classical.choice` and `Quot.sound`.

[默认模块](FQHEResearch.lean)导入全部 28 项。最后一条命令单独核验 668 个公开声明及工程内所有已导入的定理，包括私有引理。检查沿证明依赖追溯，只允许上述三条公理，遇到 `sorryAx` 会报错。

## Inspect a result · 查看单项定理

```lean
import FQHEResearch.Results.A01

#check FQHEResearch.Results.A01.original_Eq31
#check FQHEResearch.Results.A01.original_Eq31_four
#print axioms FQHEResearch.Results.A01.original_Eq31
```

The files in [Results/](FQHEResearch/Results/) re-export declarations under stable result IDs. The underlying proofs share modules in [FQHEResearch/](FQHEResearch/). The [coverage table](COVERAGE.md) records the hypotheses, physical interpretation and source for each entry. Its links to the papers are reading aids.

成果编号对应固定的导入路径。各项共用证明模块，文件名中的编号只反映该模块的来源。请按[对照表](COVERAGE.md)核对每项的假设、物理含义和 Lean 声明。论文重排时只需更新对应的阅读链接。

## Verification snapshot · 联合核验

The 28 imports give 1,760 project source modules including the top-level import file and audit. Lean 4.19.0 resolved 668 public declarations and checked the axiom dependencies of 18,568 imported project theorems. The two groups overlap. The library was rebuilt from source against the pinned dependencies. After separating the proof with external rank hypotheses, modules with unchanged sources and unchanged import closures reused the products of that same clean build. Each affected module and both entry files were rebuilt.

本次核验共 1,760 个工程源文件，包含总入口和审计。公开声明 668 个，工程定理 18,568 条，二者有重叠。先在锁定的依赖下从源码重建收到的导入闭包，再分离仍需秩输入的 I05。只有文件内容与整个导入闭包均未变化的模块沿用本轮重建产物，其他模块和两个入口均重新编译。

[Coverage by result · 分项对照](COVERAGE.md) · [I05 and N01 · 扭转与秩](../VERIFICATION.md#i05-and-n01--扭转陈数与零扭转秩)
