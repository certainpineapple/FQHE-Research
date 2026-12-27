# Lean 4 · Fractional quantum Hall states · 分数量子霍尔态

[Overview](../README.md) · [Statements and sources · 命题与源码](COVERAGE.md) · [Audit.lean](Audit.lean)

| ID | Result · 结论 | Import · 入口 |
|---|---|---|
| [A01](COVERAGE.md#a01) | Unique densest zero mode · 唯一最密零模 | [FQHEResearch.Results.A01](FQHEResearch/Results/A01.lean) |
| [A02](COVERAGE.md#a02) | Full clustering kernel · 聚类约束的完整核 | [FQHEResearch.Results.A02](FQHEResearch/Results/A02.lean) |
| [A03](COVERAGE.md#a03) | Rank of the six-body constraint · 六体条件的秩 | [FQHEResearch.Results.A03](FQHEResearch/Results/A03.lean) |
| [A04](COVERAGE.md#a04) | Selected amplitudes · 指定构型的振幅 | [FQHEResearch.Results.A04](FQHEResearch/Results/A04.lean) |
| [A05](COVERAGE.md#a05) | Six-body minimality at fixed cutoff · 固定截断下六体最小性 | [FQHEResearch.Results.A05](FQHEResearch/Results/A05.lean) |
| [A06](COVERAGE.md#a06) | Minimum equal-kernel list · 等核模型的最少项数 | [FQHEResearch.Results.A06](FQHEResearch/Results/A06.lean) |
| [A08](COVERAGE.md#a08) | Singlets squeezed from the Jain root · Jain 根构型下的受挤压单态 | [FQHEResearch.Results.A08](FQHEResearch/Results/A08.lean) |
| [A10](COVERAGE.md#a10) | Six-body minimality for growing cutoffs · 增长截断下的六体最小性 | [FQHEResearch.Results.A10](FQHEResearch/Results/A10.lean) |
| [B01](COVERAGE.md#b01) | Injectivity on two levels · 两层投影的单射性 | [FQHEResearch.Results.B01](FQHEResearch/Results/B01.lean) |
| [B02](COVERAGE.md#b02) | Inverting the lowest CF branches · 最低 CF 分支的反演 | [FQHEResearch.Results.B02](FQHEResearch/Results/B02.lean) |
| [B04](COVERAGE.md#b04) | No single-quasiparticle zero mode · 单准粒子扇区无零模 | [FQHEResearch.Results.B04](FQHEResearch/Results/B04.lean) |
| [D01](COVERAGE.md#d01) | Static effective operator · 静态有效算符 | [FQHEResearch.Results.D01](FQHEResearch/Results/D01.lean) |
| [E01](COVERAGE.md#e01) | Finite orbital counting bound · 有限轨道计数上界 | [FQHEResearch.Results.E01](FQHEResearch/Results/E01.lean) |
| [E04](COVERAGE.md#e04) | Polar orbital ranks at odd Laughlin denominators · 奇分母 Laughlin 态的极区轨道纠缠秩 | [FQHEResearch.Results.E04](FQHEResearch/Results/E04.lean) |
| [H01](COVERAGE.md#h01) | Six-body direction and spherical closed-shell degeneracy · 六体方向与球面闭壳简并 | [FQHEResearch.Results.H01](FQHEResearch/Results/H01.lean) |

## Build and check · 编译与核验

With Elan installed, run the following from the repository root. The project pins Lean 4.19.0 and its dependencies in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

安装 Elan 后，在仓库根目录执行以下命令。首次构建时下载锁定版本的依赖和 Mathlib 缓存。

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The [default module](FQHEResearch.lean) imports all 15 results. The separate audit resolves the 221 exported declarations and checks their transitive axiom dependencies along with those of every imported project theorem, including private lemmas. It rejects `sorryAx` and any axiom outside `propext`, `Classical.choice` and `Quot.sound`.

[默认模块](FQHEResearch.lean)导入全部 15 项。最后一条命令单独核验 221 个公开声明及工程内所有已导入的定理，包括私有引理。检查沿证明依赖追溯，只允许上述三条公理，遇到 `sorryAx` 会报错。

## Inspect a result · 查看单项定理

```lean
import FQHEResearch.Results.A01

#check FQHEResearch.Results.A01.original_Eq31
#check FQHEResearch.Results.A01.original_Eq31_four
#print axioms FQHEResearch.Results.A01.original_Eq31
```

The files in [Results/](FQHEResearch/Results/) re-export declarations under stable result IDs. The underlying proofs share modules in [FQHEResearch/](FQHEResearch/). The [coverage table](COVERAGE.md) records the hypotheses, physical interpretation and source for each entry. Its links to the papers are reading aids.

成果编号对应固定的导入路径。各项共用证明模块，文件名中的编号只反映该模块的来源。请按[对照表](COVERAGE.md)核对每项的假设、物理含义和 Lean 声明。论文重排时只需更新对应的阅读链接。
