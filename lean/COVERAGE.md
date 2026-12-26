# Lean coverage · 形式化证明索引

[Overview](../README.md) · [Build and audit · 编译与核验](README.md) · [A01](#a01) · [A02](#a02) · [A03](#a03)

These three results are general theorems on the sphere. The audit checks the Lean declarations and their proof dependencies. The links below let readers compare the formal objects with the physical claims in the [result index](../checks/results.txt).

三项均为球面上任意允许闭壳层的定理。公理检查覆盖 Lean 声明及其证明依赖。下表给出物理命题与形式化对象的对应，便于对照[成果索引](../checks/results.txt)逐项复核。

## Conventions · 约定

- **N = 2n, p ≥ 1, N<sub>φ</sub> = 2Q = p(N−1)+n−2, d = ⌊(N+2)/4⌋.** The integer p fixes the exchange character sign^(p−1). Even p gives fermions and odd p gives bosons. 整数 p 为偶数时取费米子，为奇数时取玻色子。
- **N ≥ 6.** Lean uses n = k+3, so the [particle index](FQHEResearch/JainA02OriginalEq13.lean#L18) `Fin (N k + 1)` has 2(k+3) elements and `(k+4)/2` is d. 四粒子边界单列在 A01、A02。The N = 4 cases are listed separately there.
- [`physicalEquiv`](FQHEResearch/JainA02PhysicalHilbert.lean#L16) identifies the flux-bounded polynomials with the physical Hilbert space. [`H0`](FQHEResearch/JainA02PhysicalH0.lean#L56) sums the two- through five-body penalties with positive couplings. [`originalH`](FQHEResearch/JainA01OriginalHamiltonian.lean#L75) adds the specified six-body projector on each six-particle subset with positive coupling. 前者把满足磁通次数上界的多项式映到物理希尔伯特空间。H₀ 是二至五体正惩罚项之和，完整哈密顿量再对每个六粒子子集加入指定的六体正投影项。N = 4 时六体和为空。

## A01

**Unique densest zero mode · 唯一最密零模**

[Lean · A01](FQHEResearch/Results/A01.lean) · [Paper I](../papers/01-jain.en.md#parent) · [第一篇](../papers/01-jain.md#parent)

On the sphere with N = 2n ≥ 4 and integer p ≥ 1, the fully projected two-level Jain state is the unique zero mode at flux N<sub>φ</sub> = p(N−1)+n−2. No zero mode exists below N<sub>φ</sub>. Even p gives fermions and odd p gives bosons.

球面上 N = 2n ≥ 4，p 为正整数。磁通 N<sub>φ</sub> = p(N−1)+n−2 时，完全投影的两层 Jain 态是唯一零模。更低磁通无零模。偶 p 为费米子，奇 p 为玻色子。

The kernel is the line through the nonzero projected state in the prescribed statistics sector. The [general state](FQHEResearch/JainA01OriginalHamiltonian.lean#L210) and [four-particle state](FQHEResearch/JainA02FourBoundary.lean#L40) use the determinant polynomial. The first two declarations identify it with the physical projection up to a nonzero factor.

唯一性在指定交换统计的子空间内成立。下表先核对投影态与行列式多项式之间的非零比例因子，再列出非零性、核与更低磁通的结论。

Exported under `FQHEResearch.Results.A01` · 已纳入默认构建与公理检查

| Statement · 命题 | Lean · 声明 | Source · 源码 |
|---|---|---|
| Projection and determinant · 完全投影与行列式 | `physical_projected_polynomial` | [JainPhysicalProjectedPolynomial.lean#L51](FQHEResearch/JainPhysicalProjectedPolynomial.lean#L51) |
| Nonzero projection factor · 投影因子非零 | `physical_projection_scalar_ne` | [JainPhysicalProjectedPolynomial.lean#L87](FQHEResearch/JainPhysicalProjectedPolynomial.lean#L87) |
| Vandermonde factorization · 范德蒙德因子分解 | `nativeResidual_spec` | [JainA02ActualCurve.lean#L65](FQHEResearch/JainA02ActualCurve.lean#L65) |
| Nonzero root coefficient · 根构型系数非零 | `actual_any_target_root_ne` | [JainAnyTargetActual.lean#L135](FQHEResearch/JainAnyTargetActual.lean#L135) |
| Flux bound · 单粒子次数上界 | `hatState_flux` | [JainA02TargetFlux.lean#L82](FQHEResearch/JainA02TargetFlux.lean#L82) |
| Exchange statistics · 交换统计 | `hatState_parity` | [JainA02TargetStatistics.lean#L113](FQHEResearch/JainA02TargetStatistics.lean#L113) |
| Nonzero state at N = 4 · 四粒子态非零 | `nativeFour_ne` | [JainA02FourBoundary.lean#L44](FQHEResearch/JainA02FourBoundary.lean#L44) |
| Membership at N = 4 · 四粒子态属于候选空间 | `nativeFour_mem` | [JainA02FourBoundary.lean#L70](FQHEResearch/JainA02FourBoundary.lean#L70) |
| Kernel at N<sub>φ</sub> · 目标磁通下的核 | `original_Eq31` | [JainA01OriginalHamiltonian.lean#L239](FQHEResearch/JainA01OriginalHamiltonian.lean#L239) |
| Lower flux · 更低磁通无零模 | `originalH_lower_flux` | [JainA01OriginalHamiltonian.lean#L256](FQHEResearch/JainA01OriginalHamiltonian.lean#L256) |
| Kernel at N<sub>φ</sub> for N = 4 · 四粒子的核 | `original_Eq31_four` | [JainA01OriginalBoundary.lean#L38](FQHEResearch/JainA01OriginalBoundary.lean#L38) |
| Lower flux for N = 4 · 四粒子的低磁通结论 | `originalH_four_lower_flux` | [JainA01OriginalBoundary.lean#L51](FQHEResearch/JainA01OriginalBoundary.lean#L51) |

## A02

**Full clustering kernel · 聚类约束的完整核**

[Lean · A02](FQHEResearch/Results/A02.lean) · [Paper I](../papers/01-jain.en.md#clustering) · [第一篇](../papers/01-jain.md#clustering)

At the target flux, the two- through five-body constraints leave exactly floor((N+2)/4) singlets. The projected states at integer q ≥ 1, rescaled by Δ to the power p−q, span this kernel. All higher clustering bounds of the same sequence leave it unchanged.

在目标磁通，二至五体约束恰好留下 floor((N+2)/4) 个旋转单态。它们由各正整数 q 的投影态乘以 Δ 的 p−q 次幂张成。加入同一系列的全部重合阶下界也不会缩小这个空间。

The [span W](FQHEResearch/JainA02ActualCurve.lean#L120) uses the natural index j = q−1 for the positive integer q. For q > p the factor Δ^(p−q) is interpreted through exact polynomial division.

生成族用自然数 j = q−1 枚举。先提取 Δ^(q−1)，再乘回 Δ^(p−1)，因此 q > p 时也得到多项式。

Exported under `FQHEResearch.Results.A02` · 已纳入默认构建与公理检查

| Statement · 命题 | Lean · 声明 | Source · 源码 |
|---|---|---|
| Span, dimension and dual · 张成空间、维数与对偶 | `original_W_eq_Z` | [JainA02OriginalEq13.lean#L60](FQHEResearch/JainA02OriginalEq13.lean#L60) |
| Physical kernel of H₀ · 二至五体共同核 | `original_Eq13` | [JainA02OriginalEq13.lean#L110](FQHEResearch/JainA02OriginalEq13.lean#L110) |
| All zero modes are singlets · 全部零模均为单态 | `original_zero_modes_singlet` | [JainA02OriginalSinglet.lean#L159](FQHEResearch/JainA02OriginalSinglet.lean#L159) |
| All particle subsets · 任意子集的重合阶约束 | `original_all_higher_channels_empty` | [JainA02AllHigher.lean#L102](FQHEResearch/JainA02AllHigher.lean#L102) |
| Dimension at N = 4 · 四粒子维数 | `W4_finrank` | [JainA02FourSpan.lean#L41](FQHEResearch/JainA02FourSpan.lean#L41) |
| Kernel at N = 4 · 四粒子共同核 | `original_four_Eq13` | [JainA02FourSpan.lean#L44](FQHEResearch/JainA02FourSpan.lean#L44) |
| Singlet at N = 4 · 四粒子旋转单态 | `four_physical_singlet` | [JainA02FourCompletion.lean#L68](FQHEResearch/JainA02FourCompletion.lean#L68) |
| No larger subsets at N = 4 · 四粒子的高体约束 | `original_four_all_higher_empty` | [JainA02FourSpan.lean#L53](FQHEResearch/JainA02FourSpan.lean#L53) |

## A03

**Rank of the six-body constraint · 六体条件的秩**

[Lean · A03](FQHEResearch/Results/A03.lean) · [Paper I](../papers/01-jain.en.md#geometry) · [第一篇](../papers/01-jain.md#geometry) · [Six-body functional](../papers/01-jain.en.md#functional) · [六体泛函](../papers/01-jain.md#functional)

Let d = floor((N+2)/4). For N ≥ 6 the dual consists of polynomials of degree at most d satisfying 2f′(0)+nf(0) = 0. Six-body measurements span precisely the subspace with f(3+1/p) = 0 and hence have rank d−1.

取 d = floor((N+2)/4)。当 N ≥ 6 时，候选空间的对偶由次数至多 d、满足 2f′(0)+nf(0) = 0 的多项式表示。六体测量恰好张满 f(3+1/p) = 0 的子空间，秩为 d−1。

The dual here is the complex linear dual of W. The [measurement span](FQHEResearch/JainA01OriginalEq30.lean#L21) includes all spectator coefficients. Its [target hyperplane](FQHEResearch/JainA01OriginalEq30.lean#L25) is defined by evaluation at [`physicalParameter (p−1)`](FQHEResearch/JainCuspNormal.lean#L36) = 3+1/p.

这里取 W 的复线性对偶。测量遍历全部旁观粒子的单项式系数。`original_Eq30` 证明张成空间与目标超平面相等，`original_physical_rank` 给出维数。

Exported under `FQHEResearch.Results.A03` · 已纳入默认构建与公理检查

| Statement · 命题 | Lean · 声明 | Source · 源码 |
|---|---|---|
| Derivative condition · 导数条件 | `V_eq_original` | [JainCuspSections.lean#L17](FQHEResearch/JainCuspSections.lean#L17) |
| Linear equivalence · 对偶空间同构 | `original_Eq4_equiv` | [JainA02OriginalEq4.lean#L144](FQHEResearch/JainA02OriginalEq4.lean#L144) |
| Evaluation on the spanning family · 在生成族上取值 | `original_Eq4_eval` | [JainA02OriginalEq4.lean#L149](FQHEResearch/JainA02OriginalEq4.lean#L149) |
| Each measurement kills the target · 测量湮灭目标态 | `original_target_measure_zero` | [JainA03PhysicalCusp.lean#L125](FQHEResearch/JainA03PhysicalCusp.lean#L125) |
| Equality of the two spaces · 测量张成整个超平面 | `original_Eq30` | [JainA01OriginalEq30.lean#L168](FQHEResearch/JainA01OriginalEq30.lean#L168) |
| Rank · 六体测量的秩 | `original_physical_rank` | [JainA01Eq30Rank.lean#L87](FQHEResearch/JainA01Eq30Rank.lean#L87) |
