# Lean coverage · 形式化证明索引

[Overview](../README.md) · [Build and audit · 编译与核验](README.md) · [A01](#a01) · [A02](#a02) · [A03](#a03) · [A04](#a04) · [A05](#a05) · [A06](#a06) · [A08](#a08) · [A10](#a10) · [B01](#b01) · [B02](#b02) · [B04](#b04) · [D01](#d01) · [E01](#e01) · [E04](#e04) · [H01](#h01)

Lean covers 15 of the 76 [indexed results](../RESULTS.md). The table for each result identifies the hypotheses, the main declarations and their source lines. The [audit](Audit.lean) includes every theorem in the imported project modules.

[成果索引](../RESULTS.md)所列 76 项中，已有 15 项完整的 Lean 证明。以下逐项列出假设、公开声明及源码位置。[公理检查](Audit.lean)覆盖已导入模块中的全部工程定理。

## A01–A03 conventions · A01–A03 的约定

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

## A04

**Selected amplitudes · 指定构型的振幅**

[Lean · A04](FQHEResearch/Results/A04.lean) · [Paper I](../papers/01-jain.en.md#transfer) · [第一篇](../papers/01-jain.md#transfer)

For any p,q ≥ 1 and n ≥ 3, two 2 × 2 matrices give all root-normalized R,S word amplitudes of Eq. (7). The target has q = p. This covers only the specified paired exponents.

任意 p,q ≥ 1、n ≥ 3，式 (7) 的 R、S 串由两个 2 × 2 矩阵给出，目标态取 q = p。仅限指定成对指数，按根系数归一化。

Write N = 2n and n = k+3. Factor the projected polynomial as Ψ<sub>q</sub> = Δ<sup>q−1</sup>Q and form Y = Δ<sup>p−1</sup>Q. The denominator is the nonzero all-R coefficient of Y. Each word `w : Fin (k+1) → Bool` specifies the n−2 interior pairs. At x = 3+1/q the [ordered product](FQHEResearch/JainA04GeneralMatrices.lean#L38) multiplies [R](FQHEResearch/JainA04LiteralMatrices.lean#L12) for `false` and [S](FQHEResearch/JainA04GeneralMatrices.lean#L15) for `true` from left to right. At q = p the last theorem gives the ratio directly for the projected tensor coefficients.

取 N = 2n，n = k+3。先从投影多项式 Ψ<sub>q</sub> 提取 Δ<sup>q−1</sup> 得 Q，再令 Y = Δ<sup>p−1</sup>Q。分母是 Y 中全选 R 的非零根系数。首尾两对固定，中间 n−2 对由 `w` 指定。取 x = 3+1/q，按串的顺序从左到右相乘，`false` 取 R，`true` 取 S。最后一条定理在 q = p 时直接给出投影张量系数之比。

Exported under `FQHEResearch.Results.A04` · 已纳入默认构建与公理检查

| Statement · 命题 | Lean · 声明 | Source · 源码 |
|---|---|---|
| Paired exponents in Eq. (7) · 式 (7) 的成对指数 | `paper_eq7_exponentsP` | [JainA04GeneralPhysicalTarget.lean#L11](FQHEResearch/JainA04GeneralPhysicalTarget.lean#L11) |
| Flux bound on each exponent · 逐粒子磁通上界 | `paper_eq7_flux_boundP` | [JainA04GeneralPhysicalTarget.lean#L47](FQHEResearch/JainA04GeneralPhysicalTarget.lean#L47) |
| S + (p+1)R is independent of p at fixed x · 固定 x 时该组合与 p 无关 | `MDP_independent` | [JainA04GeneralMatrices.lean#L22](FQHEResearch/JainA04GeneralMatrices.lean#L22) |
| Nonzero root and ratios for independent p,q · 一般 p,q 的根系数非零与振幅比 | `actual_physical_general_A04` | [JainA04GeneralMatrices.lean#L110](FQHEResearch/JainA04GeneralMatrices.lean#L110) |
| Physical tensor at q = p · 目标态的投影张量 | `actual_target_tensor_A04P` | [JainA04GeneralPhysicalTarget.lean#L72](FQHEResearch/JainA04GeneralPhysicalTarget.lean#L72) |

## A05

**Six-body minimality at fixed cutoff · 固定截断下六体最小性**

[Lean · A05](FQHEResearch/Results/A05.lean) · [Paper I](../papers/01-jain.en.md#minimality) · [第一篇](../papers/01-jain.md#minimality)

Let n = k+3 and N = 2n. The [uniformity condition](FQHEResearch/JainA05Uniform.lean) requires the same local matrix for each subset of a given order, acting separately on every spectator coefficient. The matrices commute with both angular momentum ladders and vanish above T. The signed eigenvalue equation forces each local term to kill the A02 space. In particular E = b. A sufficient bound is n ≥ T+70p+128. The proof uses finite-sphere separation for both statistics. The independent planar rank criterion has a measurement hypothesis and is unnecessary for the result. The A01 parent itself obeys the same uniformity and rotation conditions. At the stated sizes a simple eigenvalue can be achieved with order at most r exactly when r ≥ 6 and T ≥ 15p+3.

令 n = k+3、N = 2n。[同体数同作用](FQHEResearch/JainA05Uniform.lean)要求每个旁观单项式系数都受到同一个局部矩阵的作用。该矩阵与两个角动量升降算符对易，截断 T 以上为零。本征方程允许正负项，结论是每一项分别湮灭 A02 空间，因而 E = b。充分尺寸界为 n ≥ T+70p+128。两种统计性都使用球面分离法。另列的平面秩判据有测量假设，主定理不依赖它。共同截断低于 15p+3 时高体项自动为零，达到该值时 A01 的具体六体母模型给出一维核。 已验证 A01 母模型本身满足同一组均匀性和旋转条件。上述尺寸下，至多 r 体能选出非简并本征态当且仅当 r ≥ 6 且 T ≥ 15p+3。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Local determinant span · 局部行列式空间 | `U_eq_K` | [JainA05LocalEquality.lean#L21](FQHEResearch/JainA05LocalEquality.lean#L21) |
| Closed-shell slices · 闭壳切片满秩 | `physicalNative_slice` | [JainA05RankStabilitySliceLemma.lean#L28](FQHEResearch/JainA05RankStabilitySliceLemma.lean#L28) |
| Eventual slice equality · 充分大尺寸的切片等式 | `physicalNative_slice_eventual` | [JainA05RankStabilitySliceLemma.lean#L52](FQHEResearch/JainA05RankStabilitySliceLemma.lean#L52) |
| Planar criterion · 平面秩判据 | `channel_threshold` | [JainA05RankStabilityChannels.lean#L29](FQHEResearch/JainA05RankStabilityChannels.lean#L29) |
| Cancellation of both signs · 两重符号相消 | `isolate` | [JainA05ProbeCancellation.lean#L35](FQHEResearch/JainA05ProbeCancellation.lean#L35) |
| Whole measurement window · 有限窗口检测 | `detector_on_window` | [JainA05ProbeWindow.lean#L23](FQHEResearch/JainA05ProbeWindow.lean#L23) |
| Top local block · 最高体数局部矩阵 | `top_block` | [JainA05TopBlock.lean#L25](FQHEResearch/JainA05TopBlock.lean#L25) |
| Each subset · 各子集作用 | `top_subset` | [JainA05TopBlock.lean#L44](FQHEResearch/JainA05TopBlock.lean#L44) |
| Descent through the orders · 逐体数下降 | `termwise` | [JainA05Descent.lean#L17](FQHEResearch/JainA05Descent.lean#L17) |
| Kernel inclusion and energy · 核包含与能量 | `obstruction` | [JainA05Inclusion.lean#L40](FQHEResearch/JainA05Inclusion.lean#L40) |
| All orders below cutoff · 低截断时任意体数 | `all_orders` | [JainA05AnyOrder.lean#L26](FQHEResearch/JainA05AnyOrder.lean#L26) |
| A01 projector support · 原母模型的截断 | `original_six_suffices` | [JainA05SixParent.lean#L51](FQHEResearch/JainA05SixParent.lean#L51) |
| Line of physical zero modes · 物理零模直线 | `parent_line` | [JainA05SixExistence.lean#L13](FQHEResearch/JainA05SixExistence.lean#L13) |
| Simple eigenvalue · 非简并本征态 | `six_suffices` | [JainA05SixExistence.lean#L37](FQHEResearch/JainA05SixExistence.lean#L37) |
| Fixed cutoff · 固定截断 | `fixed_cutoff` | [JainA05Minimality.lean#L16](FQHEResearch/JainA05Minimality.lean#L16) |
| Necessary order and cutoff · 体数与截断下界 | `necessary` | [JainA05Minimality.lean#L24](FQHEResearch/JainA05Minimality.lean#L24) |
| Complete minimality statement · 六体最小性 | `original_minimality` | [JainA05Minimality.lean#L45](FQHEResearch/JainA05Minimality.lean#L45) |
| Uniform action of the parent · 母模型同体数同作用 | `parent_uniform` | [JainA05ParentUniform.lean#L36](FQHEResearch/JainA05ParentUniform.lean#L36) |
| Uniform construction · 统一局域构造 | `uniform_suffices` | [JainA05ParentUniform.lean#L42](FQHEResearch/JainA05ParentUniform.lean#L42) |
| Sharp order and cutoff · 精确体数与截断判据 | `sharp_iff` | [JainA05Sharp.lean#L22](FQHEResearch/JainA05Sharp.lean#L22) |

## A06

**Minimum equal-kernel list · 等核模型的最少项数**

[Lean · A06](FQHEResearch/Results/A06.lean) · [Paper I](../papers/01-jain.en.md#reduction) · [第一篇](../papers/01-jain.md#reduction)

The pair exclusions and one multiplet at each of 3p−3, 6p−2, 10p and 15p+3 have the original kernel at every flux. For a common list matching the two- through six-particle sectors the minimum is ⌊(p−1)/2⌋+4 once the flux reaches 5p+1. The separate closed-shell minimum counts additional terms under the family assumptions of §14.

保留二体排斥，并在 3p−3、6p−2、10p、15p+3 各取一个多重态，任意磁通下与原母模型等核。对同一清单同时匹配二至六粒子扇区，磁通达到 5p+1 时最少需要 ⌊(p−1)/2⌋+4 项。仅要求闭壳唯一时，按第 14 节的模型族假设另计二体项之外的最少项数。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Relative ideal on slices · 切片相对理想 | `slice_relative_iff` | [JainA06Slices.lean#L75](FQHEResearch/JainA06Slices.lean#L75) |
| Single direction · 单一方向 | `column_line` | [JainA06Proper.lean#L62](FQHEResearch/JainA06Proper.lean#L62) |
| Explicit columns · 显式列 | `column_spec` | [JainA06Column.lean#L27](FQHEResearch/JainA06Column.lean#L27) |
| Degree bounds · 次数界 | `column_bound` | [JainA06Column.lean#L58](FQHEResearch/JainA06Column.lean#L58) |
| Tensor range · 张量积像空间 | `tensor_span_eq` | [JainA06TensorRange.lean#L50](FQHEResearch/JainA06TensorRange.lean#L50) |
| Tensor projector · 张量积投影 | `projector_tensor` | [JainA06TensorRange.lean#L72](FQHEResearch/JainA06TensorRange.lean#L72) |
| Positivity · 正性 | `projector_positive` | [JainA06Projector.lean#L31](FQHEResearch/JainA06Projector.lean#L31) |
| Original six-body projector · 原六体投影 | `six_subset_eq` | [JainA06TensorRange.lean#L78](FQHEResearch/JainA06TensorRange.lean#L78) |
| Pair threshold · 二体阈值 | `pair_present_iff` | [JainA06Threshold.lean#L45](FQHEResearch/JainA06Threshold.lean#L45) |
| Column thresholds · 列阈值 | `column_present_iff` | [JainA06Threshold.lean#L33](FQHEResearch/JainA06Threshold.lean#L33) |
| Six-body threshold · 六体阈值 | `six_present_iff` | [JainA06Threshold.lean#L39](FQHEResearch/JainA06Threshold.lean#L39) |
| One-column test · 单列判据 | `column_relative_iff` | [JainA06Consequences.lean#L17](FQHEResearch/JainA06Consequences.lean#L17) |
| Combined test · 联合判据 | `reduced_relative_iff` | [JainA06Consequences.lean#L40](FQHEResearch/JainA06Consequences.lean#L40) |
| Equality at any flux · 任意磁通等核 | `reduced_equal_kernel` | [JainA06Reduced.lean#L79](FQHEResearch/JainA06Reduced.lean#L79) |
| Closed shell · 闭壳唯一性 | `reduced_closed_shell` | [JainA06Consequences.lean#L50](FQHEResearch/JainA06Consequences.lean#L50) |
| Lower flux · 低磁通空核 | `reduced_lower_flux` | [JainA06Consequences.lean#L57](FQHEResearch/JainA06Consequences.lean#L57) |
| Number of terms · 项数 | `reduced_count` | [JainA06Reduced.lean#L24](FQHEResearch/JainA06Reduced.lean#L24) |
| Physical realization · 物理实现 | `reduced_physical` | [JainA06PhysicalMinimum.lean#L36](FQHEResearch/JainA06PhysicalMinimum.lean#L36) |
| No empty terms · 方向均非零 | `reduced_nonzero` | [JainA06SixWitness.lean#L40](FQHEResearch/JainA06SixWitness.lean#L40) |
| Six-body witness · 六体见证 | `six_witness` | [JainA06SixWitness.lean#L17](FQHEResearch/JainA06SixWitness.lean#L17) |
| Lower bound · 项数下界 | `equal_kernel_lower_bound` | [JainA06Minimum.lean#L63](FQHEResearch/JainA06Minimum.lean#L63) |
| Least list length · 最短清单 | `minimum_equal_kernel` | [JainA06Minimum.lean#L77](FQHEResearch/JainA06Minimum.lean#L77) |
| Minimum for physical directions · 物理多重态最少项数 | `minimum_physical` | [JainA06PhysicalMinimum.lean#L52](FQHEResearch/JainA06PhysicalMinimum.lean#L52) |
| Closed-shell family · 闭壳模型族 | `shell_hamiltonian` | [JainA06ShellFamily.lean#L73](FQHEResearch/JainA06ShellFamily.lean#L73) |
| Additional terms · 附加项下界 | `positive_shell_lower_bound` | [JainA06ShellMinimum.lean#L37](FQHEResearch/JainA06ShellMinimum.lean#L37) |
| Four-term construction · 四项构造 | `four_terms_kernel` | [JainA06ShellMinimum.lean#L41](FQHEResearch/JainA06ShellMinimum.lean#L41) |
| Closed-shell minimum · 闭壳最少项数 | `minimum_closed_shells` | [JainA06ShellMinimum.lean#L53](FQHEResearch/JainA06ShellMinimum.lean#L53) |

## A08

**Singlets squeezed from the Jain root · Jain 根构型下的受挤压单态**

[Lean · A08](FQHEResearch/Results/A08.lean) · [Paper I](../papers/01-jain.en.md#squeezing) · [第一篇](../papers/01-jain.md#squeezing)

For N = 2n ≥ 4 and p ≥ 1, a [squeeze](FQHEResearch/JainA08SqueezeDefs.lean) moves two occupied orbitals inward and reorders them subject to statistics. The [space](FQHEResearch/JainA08Singlets.lean) intersects the span of the resulting orbits with ker L₊. Its dimension is d = ⌊(N+2)/4⌋. In the first proof the reverse inclusion and dimension use A02. The second proof uses the residual pairing upper bound, [weighted graph polynomials](FQHEResearch/JainA08GraphPolynomial.lean) and the triangular pair restrictions. The audit checks that this count does not use the projected family.

N = 2n ≥ 4，p 为正整数。一次[挤压](FQHEResearch/JainA08SqueezeDefs.lean)将两粒子的轨道向内移动，重排后仍须符合统计性。[单态空间](FQHEResearch/JainA08Singlets.lean)由所有可达轨道的张成空间与升算子的核相交得到，维数 d = ⌊(N+2)/4⌋。第一条证明用 A02 得到反向包含和维数。第二条证明以配对余式给上界，用[加权图多项式](FQHEResearch/JainA08GraphPolynomial.lean)与三角配对限制给下界。审计另查第二条证明与投影族的依赖关系。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Squeezing paths and dominance · 合法挤压与支配序等价 | `reachable_iff_dominates` | [JainA08Squeeze.lean#L112](FQHEResearch/JainA08Squeeze.lean#L112) |
| Slater and boson spans · 轨道张成与支撑条件 | `orbitalSpace_iff` | [JainA08OrbitSpan.lean#L17](FQHEResearch/JainA08OrbitSpan.lean#L17) |
| Equality and dimension · 受挤压单态空间与聚类核的相等性及维数 | `original_squeezing` | [JainA08Original.lean#L23](FQHEResearch/JainA08Original.lean#L23) |
| Physical H₀ at positive couplings · 正耦合物理 H₀ 的核 | `original_squeezing_physical` | [JainA08Original.lean#L44](FQHEResearch/JainA08Original.lean#L44) |
| Regnault–Bernevig–Haldane count · p = 2 的计数猜想 | `original_two_fifths` | [JainA08Original.lean#L57](FQHEResearch/JainA08Original.lean#L57) |
| Independent count by weighted graphs · 加权图独立计数 | `original_graph_count` | [JainA08GraphSqueezing.lean#L71](FQHEResearch/JainA08GraphSqueezing.lean#L71) |
| Explicit basis vectors · 显式图基矢 | `graphBasis_apply` | [JainA08GraphBasis.lean#L109](FQHEResearch/JainA08GraphBasis.lean#L109) |
| Expansion in the graph basis · 图基展开 | `graph_expansion` | [JainA08GraphCoordinates.lean#L21](FQHEResearch/JainA08GraphCoordinates.lean#L21) |
| Coordinates by pair restriction · 合并粒子对取坐标 | `coordinate_ratio` | [JainA08GraphCoordinates.lean#L68](FQHEResearch/JainA08GraphCoordinates.lean#L68) |
| Nonvanishing polynomial readout · 具有非零分母的多项式读出 | `coordinate_iff` | [JainA08GraphCoordinates.lean#L77](FQHEResearch/JainA08GraphCoordinates.lean#L77) |
| Root coefficient of each graph · 每个图基矢的根系数闭式 | `graph_root_coeff` | [JainA08GraphRoot.lean#L28](FQHEResearch/JainA08GraphRoot.lean#L28) |
| Root functional in graph coordinates · 图基下的根系数 | `root_coordinate` | [JainA08GraphRoot.lean#L41](FQHEResearch/JainA08GraphRoot.lean#L41) |
| Normalization of one graph coordinate · 指定图坐标的归一化 | `root_normalized_iff` | [JainA08GraphRoot.lean#L48](FQHEResearch/JainA08GraphRoot.lean#L48) |
| Affine dimension at fixed root · 根系数固定后的仿射维数 | `original_root_normalization` | [JainA08Normalization.lean#L38](FQHEResearch/JainA08Normalization.lean#L38) |
| Any d distinct projected states for N ≥ 6 · N ≥ 6 时任取 d 个互异参数的投影态成基 | `original_projected_basis` | [JainA08ProjectedBasis.lean#L58](FQHEResearch/JainA08ProjectedBasis.lean#L58) |

The count includes states with zero root coefficient. Fixing that coefficient to one gives an affine space of dimension d−1. In the projected basis the natural index q means physical q+1, as in A02. For the unaveraged graph sum in §24, only layer 1 contributes to the root for n ≥ 3. At n = 2 the only layer is 0 and its coefficient is −8. The flux-free extension in §25 is separate.

线性计数允许根系数为零，将其固定为一得到 d−1 维仿射空间。投影态基沿用 A02 的自然数编号 q，对应物理参数 q+1。第 24 节的图求和不除以置换数。n ≥ 3 时只有第 1 层贡献根系数，n = 2 时只有第 0 层，系数为 −8。第 25 节不设磁通上限的推广另计。

## A10

**Six-body minimality for growing cutoffs · 增长截断下的六体最小性**

[Lean · A10](FQHEResearch/Results/A10.lean) · [Paper I](../papers/01-jain.en.md#growing) · [第一篇](../papers/01-jain.md#growing)

The operator class and conclusion are [the same as in A05](#a05). The threshold uses only p and T at the shell in question. In `original_growing`, T is indexed by the particle number and the limsup is taken in the extended nonnegative reals. `subhalf_shells` allows either exchange character and takes the limsup only along closed shells.

[A05](#a05) 的作用条件和同能结论沿用到增长截断。充分尺寸条件只涉及该尺寸的 p 和 T。`original_growing` 以实际粒子数为下标，在扩展非负实数上取上极限。`subhalf_shells` 对两种统计性都成立，只沿闭壳取上极限。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Finite detector inputs · 有限检测输入 | `represents` | [JainA10Probe.lean#L24](FQHEResearch/JainA10Probe.lean#L24) |
| Measured polynomial · 检测恒等式 | `detect` | [JainA10Probe.lean#L61](FQHEResearch/JainA10Probe.lean#L61) |
| Rotation orbit · 旋转轨道 | `pencil_orbit` | [JainA10SeparationLift.lean#L61](FQHEResearch/JainA10SeparationLift.lean#L61) |
| Leading relative term · 相对首项 | `lift_symbol` | [JainA10SeparationSymbol.lean#L27](FQHEResearch/JainA10SeparationSymbol.lean#L27) |
| Covariance · 协变性 | `covariance` | [JainA10SeparationCovariance.lean#L61](FQHEResearch/JainA10SeparationCovariance.lean#L61) |
| Taylor expansion · 轨道展开 | `orbit_expansion` | [JainA10SeparationExpansion.lean#L59](FQHEResearch/JainA10SeparationExpansion.lean#L59) |
| Hermite matrix · 插值方阵可逆 | `hermite_bijective` | [JainA10SeparationHermite.lean#L34](FQHEResearch/JainA10SeparationHermite.lean#L34) |
| Highest-weight separation · 最高权分离 | `highest_zero_matrix` | [JainA10SeparationMatrixProof.lean#L32](FQHEResearch/JainA10SeparationMatrixProof.lean#L32) |
| Single angular channel · 单个角动量通道 | `single_channel` | [JainA10SeparationBlock.lean#L49](FQHEResearch/JainA10SeparationBlock.lean#L49) |
| Rotational closure · 旋转封闭 | `U_invariant` | [JainA10SeparationInvariant.lean#L32](FQHEResearch/JainA10SeparationInvariant.lean#L32) |
| Vanishing on the full local space · 局部空间湮灭 | `local_zero_of_detector` | [JainA10Separation.lean#L49](FQHEResearch/JainA10Separation.lean#L49) |
| Common size condition · 共同尺寸条件 | `all_ready_iff` | [JainA10WindowFixed.lean#L29](FQHEResearch/JainA10WindowFixed.lean#L29) |
| Finite-shell bound · 有限尺寸界 | `finite_shell` | [JainA10Growing.lean#L15](FQHEResearch/JainA10Growing.lean#L15) |
| Closed-shell limsup · 闭壳上极限 | `subhalf_shells` | [JainA10Growing.lean#L20](FQHEResearch/JainA10Growing.lean#L20) |
| Real bounded ratios · 有界实数比值 | `real_shells` | [JainA10Growing.lean#L25](FQHEResearch/JainA10Growing.lean#L25) |
| Growing cutoff at even p · 正偶数 p 的增长截断 | `original_growing` | [JainA10Growing.lean#L33](FQHEResearch/JainA10Growing.lean#L33) |

## B01

**Injectivity on two levels · 两层投影的单射性**

[Lean · B01](FQHEResearch/Results/B01.lean) · [Paper III](../papers/02-charged.en.md#injection) · [第三篇](../papers/02-charged.md#injection)

At fixed p ≥ 1, effective flux N<sub>φ</sub><sup>∗</sup> ≥ 0 and N ≥ N<sub>φ</sub><sup>∗</sup>+4, multiplication by Δᵖ followed by exact projection is injective on the full two-level CF space for either parity of N.

固定 p ≥ 1。有效磁通 N<sub>φ</sub><sup>∗</sup> ≥ 0、N ≥ N<sub>φ</sub><sup>∗</sup>+4 时，两层 CF 态乘 Δᵖ 再完全投影的映射单射。奇偶粒子数均适用。

Here Lean uses `m` for N<sub>φ</sub><sup>∗</sup> and `q` for N−1, so N<sub>φ</sub> = pq+m. The two levels have m+1 and m+3 orbitals. The [exterior coordinates](FQHEResearch/ChargedB01LiteralDomain.lean#L23) describe their full N-particle exterior power. The [projection](FQHEResearch/ChargedB01PowerPhysicalFinal.lean#L10) uses the [spinor basis](FQHEResearch/ChargedB01PowerPhysicalBasis.lean#L27) and the [sphere integral](FQHEResearch/ChargedB01PowerIntegralEq4.lean#L7) for each LLL coefficient. Multiplication by (N<sub>φ</sub>+2)ᴺ gives the algebraic map. The image has complex dimension C(2m+4,N), zero when N exceeds the shell capacity.

本节 Lean 参数 `m` 表示有效磁通 N<sub>φ</sub><sup>∗</sup>，`q` 表示 N−1，电子磁通为 N<sub>φ</sub> = pq+m。两层分别有 m+1 和 m+3 个轨道。定义域取整个 N 粒子外幂，允许任意 Slater 行列式的线性组合。对每个最低朗道能级系数计算球面积分后，乘以公共因子 (N<sub>φ</sub>+2)ᴺ 即得到代数映射。像空间复维数为 C(2m+4,N)，超过壳层容量时为零。

Exported under `FQHEResearch.Results.B01` · 已纳入默认构建与公理检查

| Statement · 命题 | Lean · 声明 | Source · 源码 |
|---|---|---|
| Two-level capacity · 两层总轨道数 | `chargedB01PowerShellCapacity` | [ChargedB01PowerFluxVacancy.lean#L13](FQHEResearch/ChargedB01PowerFluxVacancy.lean#L13) |
| Integral and algebraic maps · 积分投影与代数映射的比例 | `chargedPowerActualProjection_scaled` | [ChargedB01PowerPhysicalFinal.lean#L17](FQHEResearch/ChargedB01PowerPhysicalFinal.lean#L17) |
| Injectivity of the physical projection · 物理投影单射 | `chargedPowerActualProjection_injective` | [ChargedB01PowerPhysicalFinal.lean#L37](FQHEResearch/ChargedB01PowerPhysicalFinal.lean#L37) |
| Linear map agrees with the integral · 线性映射与积分逐点相等 | `chargedPowerActualLinear_eq` | [ChargedB01PowerPhysicalFinal.lean#L50](FQHEResearch/ChargedB01PowerPhysicalFinal.lean#L50) |
| Dimension of the image · 像空间维数 | `chargedPowerActualLinear_finrank` | [ChargedB01PowerPhysicalFinal.lean#L65](FQHEResearch/ChargedB01PowerPhysicalFinal.lean#L65) |
| Odd p gives bosons · 奇 p 的交换对称性 | `chargedPowerActualProjection_bosonic` | [ChargedB01PowerStatistics.lean#L7](FQHEResearch/ChargedB01PowerStatistics.lean#L7) |
| Even p gives fermions · 偶 p 的交换反对称性 | `chargedPowerActualProjection_fermionic` | [ChargedB01PowerStatistics.lean#L15](FQHEResearch/ChargedB01PowerStatistics.lean#L15) |

## B02

**Inverting the lowest CF branches · 最低 CF 分支的反演**

[Lean · B02](FQHEResearch/Results/B02.lean) · [Paper III](../papers/02-charged.en.md#inversion) · [第三篇](../papers/02-charged.md#inversion)

Start from N = 2n, n ≥ 2, with integer p ≥ 1. For 1 ≤ d ≤ n+1 the added-flux map has rank C(n+d+1,2d). For d ≥ 1 and n ≥ 3d the removed-flux map has rank C(n+3−d,2d). Both left inverses use [finite interpolation](FQHEResearch/ChargedB02GridRecovery.lean). The first includes the empty upper determinant at d = n+1. The second includes the all-triple case n = 3d and works with a single bounded spinor choice for all occupations.

从 N = 2n、n ≥ 2 的闭壳出发，p 为正整数。加 d 个磁通时，1 ≤ d ≤ n+1，像维数为 C(n+d+1,2d)。减 d 个磁通时，d ≥ 1 且 n ≥ 3d，像维数为 C(n+3−d,2d)。两个左逆均用[有限插值](FQHEResearch/ChargedB02GridRecovery.lean)构造。前者包括 d = n+1 的空行列式，后者包括 n = 3d 的全三人组，同一组有界旋量适用于全部占据。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Sphere integral on occupied determinants · 轨道行列式的球面积分 | `chargedB02IntegralMap_eq` | [ChargedB02QHIntegral.lean#L21](FQHEResearch/ChargedB02QHIntegral.lean#L21) |
| Added flux, all p · 加磁通的线性左逆与维数 | `chargedB02_QH_sphere` | [ChargedB02QHSphere.lean#L63](FQHEResearch/ChargedB02QHSphere.lean#L63) |
| Added flux at p = 2 · 加磁通的网格反演 | `chargedB02_QH_recovery` | [ChargedB02QHGrid.lean#L46](FQHEResearch/ChargedB02QHGrid.lean#L46) |
| Removed flux at p = 2 · 减磁通的网格反演 | `chargedB02_QP_recovery` | [ChargedB02QPGridTrimers.lean#L79](FQHEResearch/ChargedB02QPGridTrimers.lean#L79) |
| Quadratic spinor realization at p = 2 · 二次旋量实现 | `chargedB02_QP_sphere` | [ChargedB02QPSphere.lean#L59](FQHEResearch/ChargedB02QPSphere.lean#L59) |
| Local three-particle extraction · 三粒子局部取系数 | `trimer_local` | [ChargedB02PowerTrimerLocal.lean#L47](FQHEResearch/ChargedB02PowerTrimerLocal.lean#L47) |
| All triples · 全三人组的提取 | `all_physical` | [ChargedB02PowerTrimerChain.lean#L89](FQHEResearch/ChargedB02PowerTrimerChain.lean#L89) |
| Triples and pairs · 三人组与二人组的混合提取 | `mixed_physical` | [ChargedB02PowerMixedChain.lean#L62](FQHEResearch/ChargedB02PowerMixedChain.lean#L62) |
| Nonvanishing weight · 插值余因子非零 | `weight_ne` | [ChargedB02PowerQPRecovery.lean#L11](FQHEResearch/ChargedB02PowerQPRecovery.lean#L11) |
| Algebraic inverse · 微分投影的左逆 | `recovery` | [ChargedB02PowerQPRecovery.lean#L35](FQHEResearch/ChargedB02PowerQPRecovery.lean#L35) |
| Coefficient of the integral · 积分系数 | `integralCoeff_eq` | [ChargedB02PowerQPIntegral.lean#L115](FQHEResearch/ChargedB02PowerQPIntegral.lean#L115) |
| Integral and tensor maps · 积分与张量映射 | `actualProjection_eq` | [ChargedB02PowerQPIntegral.lean#L132](FQHEResearch/ChargedB02PowerQPIntegral.lean#L132) |
| Common normalization · 各占据的公共归一化 | `physical_scaled` | [ChargedB02PowerQPPhysical.lean#L30](FQHEResearch/ChargedB02PowerQPPhysical.lean#L30) |
| Physical reconstruction · 物理振幅反演 | `physical_recover` | [ChargedB02PowerQPPhysical.lean#L69](FQHEResearch/ChargedB02PowerQPPhysical.lean#L69) |
| Removed flux, all p · 减磁通的线性左逆与维数 | `sphere` | [ChargedB02PowerQPSphere.lean#L44](FQHEResearch/ChargedB02PowerQPSphere.lean#L44) |

In the removed-flux proof `s` denotes p. For p ≥ 3 the decoder first extracts order p−3 in a pair and then order 2p in the third slot. This proves the indexed inversion statement by a different functional from (B.5). The coefficients in (B.6) for that particular direction and the additional decomposition (B.9) are separate questions.

减磁通证明用 `s` 表示 p。p ≥ 3 时先对一对粒子取 p−3 阶，再对第三粒子取 2p 阶。这个取系数方式与 (B.5) 的方向不同，直接证明索引所列的反演与维数。(B.6) 指定方向的常数及 (B.9) 的附加直和分解另计。

## B04

**No single-quasiparticle zero mode · 单准粒子扇区无零模**

[Lean · B04](FQHEResearch/Results/B04.lean) · [Paper III](../papers/02-charged.en.md#singleparticle) · [第三篇](../papers/02-charged.md#singleparticle)

For p ≥ 1 and N = 2n+1, n ≥ 2, the single-quasiparticle flux is (2p+1)n−2. After dividing out Δ<sup>p−1</sup>, the coordinate bounds force incompatible lower and upper bounds on the number of nonempty groups. This proves absence of a zero mode at every flux up to this value without selecting a highest weight or using the six-body term. This proof uses coordinate degrees in place of the total-degree estimate (B.27).

取正整数 p，N = 2n+1，n ≥ 2。单准粒子磁通为 (2p+1)n−2。除去 Δ<sup>p−1</sup> 后，各变量的次数限制使非空分组数的上下界互相矛盾，从而排除该磁通及以下的零模。证明直接使用逐变量次数，无需选取最高权态，也不依赖六体项，另给出了一条绕过 (B.27) 总次数估计的证明。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Odd residual degree obstruction · 奇数粒子余式的逐变量次数障碍 | `quotient_zero` | [ChargedB04OddBound.lean#L19](FQHEResearch/ChargedB04OddBound.lean#L19) |
| Trivial two- to five-body kernel · 二至五体核为零 | `original_H0_empty` | [ChargedB04Empty.lean#L20](FQHEResearch/ChargedB04Empty.lean#L20) |
| Trivial full kernel at and below the specified flux · 目标磁通及以下的完整核为零 | `original_parent_empty` | [ChargedB04Empty.lean#L27](FQHEResearch/ChargedB04Empty.lean#L27) |
| Sector parameters · 粒子数、磁通与维数换元 | `counts` | [ChargedB04Projection.lean#L17](FQHEResearch/ChargedB04Projection.lean#L17) |
| Existence of physical third-shell rows · 第三层物理行存在 | `rows_exists` | [ChargedB04Flux.lean#L11](FQHEResearch/ChargedB04Flux.lean#L11) |
| Left inverse and dimension · 完全投影的左逆及维数 | `recover` | [ChargedB04Projection.lean#L58](FQHEResearch/ChargedB04Projection.lean#L58) |
| Flux bound · 球面磁通上限 | `project_mem` | [ChargedB04Flux.lean#L29](FQHEResearch/ChargedB04Flux.lean#L29) |
| Exchange statistics · 交换统计性 | `project_statistics` | [ChargedB04Statistics.lean#L66](FQHEResearch/ChargedB04Statistics.lean#L66) |
| Trimer and pair readout · 一组三人及其余各对的读出 | `readout` | [ChargedB04Readout.lean#L54](FQHEResearch/ChargedB04Readout.lean#L54) |
| Nonzero scalar · 非零常数 | `prefactor_ne` | [ChargedB04ReadoutFactor.lean#L45](FQHEResearch/ChargedB04ReadoutFactor.lean#L45) |
| Distinct-center factors · 互异中心的非零因子 | `cross_ne` | [ChargedB04ReadoutFactor.lean#L55](FQHEResearch/ChargedB04ReadoutFactor.lean#L55) |
| Full electron ladder · 电子升降链 | `ladder` | [ChargedB04Ladder.lean#L35](FQHEResearch/ChargedB04Ladder.lean#L35) |
| Squared angular momentum · 总角动量平方 | `project_casimir` | [ChargedB04Ladder.lean#L92](FQHEResearch/ChargedB04Ladder.lean#L92) |
| Nonzero jet at order 3p−3 · 三粒子非零系数 | `forbidden_jet` | [ChargedB04TrimerOrder.lean#L87](FQHEResearch/ChargedB04TrimerOrder.lean#L87) |
| Three-body penalty · 三体投影非零 | `trimer_projector_ne` | [ChargedB04Penalty.lean#L11](FQHEResearch/ChargedB04Penalty.lean#L11) |
| Positive expectation of H₀ · H₀ 的期望严格为正 | `energy_positive` | [ChargedB04Penalty.lean#L34](FQHEResearch/ChargedB04Penalty.lean#L34) |

The projection uses s = p and m = n−2. Occupation (m+1,m+3,1) gives m+5 states. The ladder and the Casimir eigenvalue (m+4)(m+6) for 4L² give spin (m+4)/2. The readout follows the B02 derivative convention and proves the product formula for arbitrary distinct centers. A positive expectation does not determine the ordering of the excited states.

投影部分以 s 表示 p，以 m 表示 n−2。占据 (m+1,m+3,1) 给出 m+5 个态。电子升降链及 4L² 的本征值 (m+4)(m+6) 确定角动量为 (m+4)/2。沿用 B02 的混合偏导约定，对任意互异中心验证读出乘积式。正期望不决定激发态的能量排序。

## D01

**Static effective operator · 静态有效算符**

[Lean · D01](FQHEResearch/Results/D01.lean) · [Paper IV](../papers/03-schur.en.md#elimination) · [第四篇](../papers/03-schur.md#elimination)

The abstract minimum holds for arbitrary finite-dimensional positive semidefinite blocks, including singular D. The sphere uses all relative coefficients of total degree below p at positive flux, with the lowest-level overlaps held fixed. The plane uses a fixed angular momentum block of the normalized oscillator model. The p = 2 weights implement the TK convention in (D.1).

任意有限维半正定分块都允许 D 奇异。球面部分在正磁通下取相对总次数小于 p 的全部系数，并固定最低朗道能级的重叠。平面部分采用归一化振子模型的定角动量块。p = 2 使用式 (D.1) 的 TK 权重。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Moore–Penrose equations · 广义逆四方程 | `penrose_equations` | [StaticD01Penrose.lean#L48](FQHEResearch/StaticD01Penrose.lean#L48) |
| Block kernel · 分块核 | `ker_D_le_ker_B` | [StaticD01Blocks.lean#L64](FQHEResearch/StaticD01Blocks.lean#L64) |
| Off-diagonal adjoint · 非对角块伴随 | `adjoint_B` | [StaticD01Blocks.lean#L50](FQHEResearch/StaticD01Blocks.lean#L50) |
| Range compatibility · 像空间相容性 | `adjoint_mem_range` | [StaticD01Blocks.lean#L69](FQHEResearch/StaticD01Blocks.lean#L69) |
| Projected lift · 提升的投影 | `project_lift` | [StaticD01Blocks.lean#L28](FQHEResearch/StaticD01Blocks.lean#L28) |
| Lift equation · 提升方程 | `lift_equation` | [StaticD01Blocks.lean#L74](FQHEResearch/StaticD01Blocks.lean#L74) |
| Completion of squares · 配方恒等式 | `complete_square` | [StaticD01Minimum.lean#L60](FQHEResearch/StaticD01Minimum.lean#L60) |
| Static minimum · 静态极小值 | `static_minimum` | [StaticD01Minimum.lean#L72](FQHEResearch/StaticD01Minimum.lean#L72) |
| Gram representation · Gram 表示 | `schur_gram` | [StaticD01Minimum.lean#L27](FQHEResearch/StaticD01Minimum.lean#L27) |
| Positivity · 半正定性 | `schur_positive` | [StaticD01Minimum.lean#L34](FQHEResearch/StaticD01Minimum.lean#L34) |
| Kernel after elimination · 消元后的核 | `schur_kernel` | [StaticD01Minimum.lean#L80](FQHEResearch/StaticD01Minimum.lean#L80) |
| All minimizers · 全部极小点 | `minimizer_iff` | [StaticD01Lift.lean#L14](FQHEResearch/StaticD01Lift.lean#L14) |
| Least-norm lift · 最小范数提升 | `unique_least_norm` | [StaticD01Lift.lean#L34](FQHEResearch/StaticD01Lift.lean#L34) |
| Operator bounds · 算符界 | `schur_bounds` | [StaticD01Lift.lean#L43](FQHEResearch/StaticD01Lift.lean#L43) |
| Optimal bound · 最强下界 | `strongest_bound` | [StaticD01Lift.lean#L49](FQHEResearch/StaticD01Lift.lean#L49) |
| Penalty model · 惩罚项极小值 | `penalty_minimum` | [StaticD01Gram.lean#L58](FQHEResearch/StaticD01Gram.lean#L58) |
| TK weight · TK 权重 | `tk_weight` | [StaticD01Weights.lean#L31](FQHEResearch/StaticD01Weights.lean#L31) |
| TK normalization · TK 定标 | `tk_normalization` | [StaticD01Weights.lean#L38](FQHEResearch/StaticD01Weights.lean#L38) |
| Unit spinor · 单位旋量 | `spinor_unit` | [StaticD01Spinor.lean#L21](FQHEResearch/StaticD01Spinor.lean#L21) |
| All contact degrees · 全部接触次数 | `all_channels` | [StaticD01Contact.lean#L42](FQHEResearch/StaticD01Contact.lean#L42) |
| Orbital injection · 轨道嵌入 | `physicalMap_injective` | [StaticD01Tensor.lean#L70](FQHEResearch/StaticD01Tensor.lean#L70) |
| Spherical inner product · 球面内积 | `physical_inner` | [StaticD01Physical.lean#L35](FQHEResearch/StaticD01Physical.lean#L35) |
| Fixed LLL amplitude · 固定最低层振幅 | `fixed_LLL` | [StaticD01Physical.lean#L63](FQHEResearch/StaticD01Physical.lean#L63) |
| Contact kernel · 接触核 | `contact_zero_iff` | [StaticD01Contact.lean#L63](FQHEResearch/StaticD01Contact.lean#L63) |
| Spherical energy · 球面能量 | `contact_energy` | [StaticD01Sphere.lean#L25](FQHEResearch/StaticD01Sphere.lean#L25) |
| Physical sphere minimum · 球面物理极小值 | `physical_minimum` | [StaticD01Physical.lean#L75](FQHEResearch/StaticD01Physical.lean#L75) |
| Physical sphere kernel · 球面物理核 | `physical_kernel` | [StaticD01Physical.lean#L80](FQHEResearch/StaticD01Physical.lean#L80) |
| Zero energy · 零能判别 | `energy_zero` | [StaticD01Positive.lean#L17](FQHEResearch/StaticD01Positive.lean#L17) |
| Gaussian measure · 高斯测度 | `gaussian_density` | [StaticD01PlaneRadial.lean#L19](FQHEResearch/StaticD01PlaneRadial.lean#L19) |
| Guiding-center bound · 导引中心上界 | `guiding_bound` | [StaticD01PlaneMinimum.lean#L51](FQHEResearch/StaticD01PlaneMinimum.lean#L51) |
| Weighted pair · 带权粒子对 | `weightedPair_eval` | [StaticD01PlaneMinimum.lean#L24](FQHEResearch/StaticD01PlaneMinimum.lean#L24) |
| Plane energy · 平面能量 | `plane_energy` | [StaticD01PlaneMinimum.lean#L69](FQHEResearch/StaticD01PlaneMinimum.lean#L69) |
| Plane minimum · 平面极小值 | `plane_minimum` | [StaticD01PlaneMinimum.lean#L98](FQHEResearch/StaticD01PlaneMinimum.lean#L98) |

## E01

**Finite orbital counting bound · 有限轨道计数上界**

[Lean · E01](FQHEResearch/Results/E01.lean) · [Paper X](../papers/08-laughlin-oes.en.md#bound) · [第十篇](../papers/08-laughlin-oes.md#bound)

A and B count orbitals on opposite sides of the cut. The labelled coefficient matrix of Δ<sup>m</sup> and its occupation matrix have equal rank. Independent nonzero row and column normalizations preserve the count. The smaller of the two partition counts bounds both the rank of the reduced density matrix and the number of nonzero singular values counted with multiplicity. Blocks of unequal offset vanish.

A 和 B 为切口两侧的轨道数。Δ<sup>m</sup> 的带标号系数矩阵与占据矩阵等秩，非零的行列归一化因子保持该秩。两侧矩形分拆数的较小值同时给出约化密度矩阵的秩上界与非零奇异值个数的上界，重数计入。偏移量不同的分块为零。证明通过居中系数检测，不依赖完整的 Jack 多项式展开。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Window detection · 窗口检测 | `window_detection` | [LaughlinE01Window.lean#L31](FQHEResearch/LaughlinE01Window.lean#L31) |
| One-side bound · 单侧上界 | `window_rank_le` | [LaughlinE01Rank.lean#L29](FQHEResearch/LaughlinE01Rank.lean#L29) |
| Slice factorization · 切片分解 | `slice_factor` | [LaughlinE01Slices.lean#L73](FQHEResearch/LaughlinE01Slices.lean#L73) |
| Reflected block · 南北反射 | `block_reflect` | [LaughlinE01Block.lean#L38](FQHEResearch/LaughlinE01Block.lean#L38) |
| Unequal offsets · 不同偏移量之间的系数为零 | `off_block_zero` | [LaughlinE01Offsets.lean#L44](FQHEResearch/LaughlinE01Offsets.lean#L44) |
| Two-sided bound · 双侧上界 | `block_rank_le` | [LaughlinE01Block.lean#L81](FQHEResearch/LaughlinE01Block.lean#L81) |
| Occupation matrix · 占据矩阵 | `occupation_rank` | [LaughlinE01Physical.lean#L32](FQHEResearch/LaughlinE01Physical.lean#L32) |
| Normalization · 归一化 | `amplitudes_rank` | [LaughlinE01Physical.lean#L49](FQHEResearch/LaughlinE01Physical.lean#L49) |
| Reduced matrix · 约化密度矩阵 | `density_rank` | [LaughlinE01Physical.lean#L64](FQHEResearch/LaughlinE01Physical.lean#L64) |
| Amplitude bound · 振幅秩上界 | `amplitudes_rank_le` | [LaughlinE01Physical.lean#L70](FQHEResearch/LaughlinE01Physical.lean#L70) |
| Density bound · 密度矩阵秩上界 | `density_rank_le` | [LaughlinE01Physical.lean#L78](FQHEResearch/LaughlinE01Physical.lean#L78) |
| Singular values and rank · 非零奇异值个数与秩 | `singularCount_eq_rank` | [LaughlinE01Singular.lean#L18](FQHEResearch/LaughlinE01Singular.lean#L18) |
| Singular-value count · 非零奇异值个数上界 | `singular_count_le` | [LaughlinE01Singular.lean#L31](FQHEResearch/LaughlinE01Singular.lean#L31) |

## E04

**Polar orbital ranks at odd Laughlin denominators · 奇分母 Laughlin 态的极区轨道纠缠秩**

[Lean · E04](FQHEResearch/Results/E04.lean) · [Paper X](../papers/08-laughlin-oes.en.md#oddranks) · [第十篇](../papers/08-laughlin-oes.md#oddranks)

For a positive retained particle count a, `polar_rank` gives the number of partitions of d in an a × (ℓ−1−r(a−1)) rectangle at orbital sum m·a(a−1)/2+d. The proof uses a real polynomial pairing and passes to the complex density matrix. Separate statements handle negative width, orbital sums below the root, and the vacuum.

保留粒子数 a 为正时，`polar_rank` 给出轨道和 m·a(a−1)/2+d 处的精确秩，等于 a 行、ℓ−1−r(a−1) 列的矩形内大小为 d 的分拆数。先在实多项式上证明配对非退化，再转到复密度矩阵。负宽度、低于根构型的轨道和及真空分块分别处理。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Sphere chart · 球面坐标 | `sphere_polar_wave` | [LaughlinE04Sphere.lean#L27](FQHEResearch/LaughlinE04Sphere.lean#L27) |
| Scaling and phase · 缩放与相位 | `scaled_density_rank` | [LaughlinE04Sphere.lean#L55](FQHEResearch/LaughlinE04Sphere.lean#L55) |
| Window dimension · 窗口维数 | `window_finrank` | [LaughlinE04Basis.lean#L57](FQHEResearch/LaughlinE04Basis.lean#L57) |
| Nondegenerate pairing · 非退化配对 | `nondegenerate` | [LaughlinE04Full.lean#L33](FQHEResearch/LaughlinE04Full.lean#L33) |
| Schmidt expansion · Schmidt 展开 | `schmidt_expansion` | [LaughlinE04Schmidt.lean#L62](FQHEResearch/LaughlinE04Schmidt.lean#L62) |
| Reduced block · 约化块 | `reduced_rank` | [LaughlinE04Trace.lean#L51](FQHEResearch/LaughlinE04Trace.lean#L51) |
| Exact polar rank · 极区精确秩 | `polar_rank` | [LaughlinE04Polar.lean#L30](FQHEResearch/LaughlinE04Polar.lean#L30) |
| Negative width · 负宽度 | `negative_width_rank` | [LaughlinE04Polar.lean#L41](FQHEResearch/LaughlinE04Polar.lean#L41) |
| Below the root · 低于根构型 | `below_root_rank` | [LaughlinE04Polar.lean#L53](FQHEResearch/LaughlinE04Polar.lean#L53) |
| Vacuum · 真空 | `vacuum_rank` | [LaughlinE04Polar.lean#L58](FQHEResearch/LaughlinE04Polar.lean#L58) |
| Vacuum at positive sum · 真空正轨道和 | `vacuum_positive_sum` | [LaughlinE04Polar.lean#L67](FQHEResearch/LaughlinE04Polar.lean#L67) |

## H01

**Six-body direction and spherical closed-shell degeneracy · 六体方向与球面闭壳简并**

[Lean · H01](FQHEResearch/Results/H01.lean) · [Paper VIII](../papers/06-pairing.en.md#interpolation) · [第八篇](../papers/06-pairing.md#interpolation)

The six-body row is given in the electronic coefficient coordinates of (K.11). The kernel uses every labelled subset, its full descending multiplet and arbitrary positive strengths. `none` represents infinity. With n = k+3 the exceptional case is t = 2/3, k even and k ≥ 2. There the regular and paired electronic wavefunctions form a basis.

六体方向采用式 (K.11) 的电子单项式系数坐标。核条件包括每组标号、完整的下降多重态及任意正耦合。`none` 表示无穷远点。取 n = k+3，唯一例外是 t = 2/3、k 为偶数且 k ≥ 2，此时普通态与配对态构成一组基。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Particle and flux counts · 粒子数与磁通 | `shell_parameters` | [PairedH01ClosedShell.lean#L18](FQHEResearch/PairedH01ClosedShell.lean#L18) |
| Coexistence sizes · 共存尺寸 | `coexist_iff` | [PairedH01Upper.lean#L45](FQHEResearch/PairedH01Upper.lean#L45) |
| Regular curve · 普通态曲线 | `regular_apply` | [PairedH01Curve.lean#L48](FQHEResearch/PairedH01Curve.lean#L48) |
| Projection samples · 投影采样点 | `physical_regular_sample` | [PairedH01Identification.lean#L23](FQHEResearch/PairedH01Identification.lean#L23) |
| Regular state nonzero · 普通态非零 | `physical_regular_ne` | [PairedH01Identification.lean#L28](FQHEResearch/PairedH01Identification.lean#L28) |
| Four prefix coordinates · 四个前缀系数 | `prefix_coordinates` | [PairedH01Projective.lean#L15](FQHEResearch/PairedH01Projective.lean#L15) |
| Homogeneous row · 齐次六体行 | `projectiveRow_eq` | [PairedH01Projective.lean#L54](FQHEResearch/PairedH01Projective.lean#L54) |
| Projective criterion · 射影判据 | `physical_projective_iff` | [PairedH01Identification.lean#L40](FQHEResearch/PairedH01Identification.lean#L40) |
| Paired polynomial · 配对多项式 | `paired_transport` | [PairedH01Nonzero.lean#L53](FQHEResearch/PairedH01Nonzero.lean#L53) |
| Paired state nonzero · 配对态非零 | `paired_ne` | [PairedH01Nonzero.lean#L29](FQHEResearch/PairedH01Nonzero.lean#L29) |
| Two compatible contacts · 两处接触核 | `paired_both` | [PairedH01Contact.lean#L63](FQHEResearch/PairedH01Contact.lean#L63) |
| Sphere kernel · 球面物理核 | `sphere_eq_map` | [PairedH01Sphere.lean#L46](FQHEResearch/PairedH01Sphere.lean#L46) |
| Singlet property · 旋转单态 | `closed_shell_singlet` | [PairedH01Identification.lean#L45](FQHEResearch/PairedH01Identification.lean#L45) |
| Dimension · 核维数 | `closed_shell_dimension` | [PairedH01ClosedShell.lean#L34](FQHEResearch/PairedH01ClosedShell.lean#L34) |
| Regular line · 普通态直线 | `closed_shell_line` | [PairedH01ClosedShell.lean#L45](FQHEResearch/PairedH01ClosedShell.lean#L45) |
| Infinity · 无穷远点 | `closed_shell_infinity` | [PairedH01ClosedShell.lean#L50](FQHEResearch/PairedH01ClosedShell.lean#L50) |
| Two-state basis · 两支成基 | `closed_shell_basis` | [PairedH01ClosedShell.lean#L57](FQHEResearch/PairedH01ClosedShell.lean#L57) |
