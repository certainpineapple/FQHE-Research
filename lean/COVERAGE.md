# Lean coverage · 形式化证明索引

[Overview](../README.md) · [Build and audit · 编译与核验](README.md) · [A01](#a01) · [A02](#a02) · [A03](#a03) · [A04](#a04) · [A05](#a05) · [A06](#a06) · [A07](#a07) · [A08](#a08) · [A09](#a09) · [A10](#a10) · [B01](#b01) · [B02](#b02) · [B03](#b03) · [B04](#b04) · [B05](#b05) · [B06](#b06) · [B09](#b09) · [C01](#c01) · [C02](#c02) · [D01](#d01) · [D02](#d02) · [D03](#d03) · [D04](#d04) · [D05](#d05) · [D06](#d06) · [E01](#e01) · [E02](#e02) · [E03](#e03) · [E04](#e04) · [E05](#e05) · [F05](#f05) · [H01](#h01) · [H03](#h03) · [H04](#h04) · [JK01](#jk01) · [JK02](#jk02) · [JK04](#jk04)

Lean covers 37 of the 94 [indexed results](../RESULTS.md). Coverage follows each result ID through changes in paper layout. Of the 18 [projection results](../JK.md), [JK01](#jk01), [JK02](#jk02) and [JK04](#jk04) have complete Lean proofs. Each table links the named declarations to their source lines. The [audit](Audit.lean) checks every theorem in the imported project modules.

[成果索引](../RESULTS.md)所列 94 项中，37 项有完整 Lean 证明。形式化证明按稳定的成果编号索引，论文重排时沿用原编号。[投影专题](../JK.md)的 18 项中已覆盖 [JK01](#jk01)、[JK02](#jk02)、[JK04](#jk04)。下表逐项列出适用范围、公开声明及源码位置。[公理检查](Audit.lean)覆盖已导入模块中的全部工程定理。

**Scope of I05 · I05 的范围**

The zero-twist ranks 7 and 77 come from [N01](../RESULTS.md#n01). The implication from those ranks to the Chern numbers does not include the construction and rank proofs. [I05](../RESULTS.md#i05) is excluded from this Lean count.

[I05](../RESULTS.md#i05) 的陈数推导使用 [N01](../RESULTS.md#n01) 的零扭转秩 7 和 77。投影态构造及这两个秩尚未在本次 Lean 证明中闭合，I05 未计入完整覆盖数。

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

## A07

**Explicit local contact operators · 显式局域接触算符**

[Lean · A07](FQHEResearch/Results/A07.lean) · [Paper I](../papers/01-jain.en.md#contact) · [第一篇](../papers/01-jain.md#contact)

Contact derivatives reproduce the reduced operator on the full lowest Landau level. The explicit six-particle rows are evaluated in the prescribed exchange sector. The pair terms are unchanged. The remaining derivative orders are 3p−3, 6p−2, 10p and 15p+3. At p = 2 and flux six, the four-fermion operators with unit couplings have different positive spectra, counted with multiplicity. The strict inequality follows from a nonzero omitted projector component and the spectral theorem.

接触导数在整个最低朗道能级上还原精简算符。显式的六体三行公式用于给定交换统计的子空间。保留二体项，另四项的导数阶数依次为 3p−3、6p−2、10p、15p+3。取 p = 2、磁通 6、四个费米子且各耦合为 1，被省去的投影有非零分量，因此两算符的迹严格不同。谱定理进一步给出按重数计的正谱不同。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Radial integral · 径向积分 | `radial_choose` | [JainA07Radial.lean#L51](FQHEResearch/JainA07Radial.lean#L51) |
| Phase integral · 相位积分 | `phase_integral` | [JainA07Angular.lean#L23](FQHEResearch/JainA07Angular.lean#L23) |
| Spherical pairing · 球面积分配对 | `sphere_pair` | [JainA07Sphere.lean#L33](FQHEResearch/JainA07Sphere.lean#L33) |
| Chart weight · 坐标图权重 | `chart_weight` | [JainA07Affine.lean#L20](FQHEResearch/JainA07Affine.lean#L20) |
| Orbital spin · 轨道自旋 | `spin_eq` | [JainA07Descendants.lean#L19](FQHEResearch/JainA07Descendants.lean#L19) |
| Orthogonal descendants · 后裔正交 | `descendant_orthogonal` | [JainA07Descendants.lean#L51](FQHEResearch/JainA07Descendants.lean#L51) |
| Descendant norm · 后裔范数平方 | `descendant_square` | [JainA07Descendants.lean#L78](FQHEResearch/JainA07Descendants.lean#L78) |
| End of ladder · 梯链终止 | `descendant_zero` | [JainA07Descendants.lean#L69](FQHEResearch/JainA07Descendants.lean#L69) |
| Coincident derivative · 重合点导数 | `D_coeff_zero` | [JainA07Coincide.lean#L39](FQHEResearch/JainA07Coincide.lean#L39) |
| Derivative order · 导数阶数 | `differential_order` | [JainA07Orders.lean#L15](FQHEResearch/JainA07Orders.lean#L15) |
| Reduced list and orders · 精简项与阶数 | `reduced_orders` | [JainA07Orders.lean#L26](FQHEResearch/JainA07Orders.lean#L26) |
| Differential readout · 微分读数 | `differential_readout` | [JainA07Readout.lean#L18](FQHEResearch/JainA07Readout.lean#L18) |
| Weighted norm · 带权范数 | `Z_weighted` | [JainA07Norm.lean#L15](FQHEResearch/JainA07Norm.lean#L15) |
| Row normalization · 行归一化 | `Z_rows` | [JainA07Norm.lean#L38](FQHEResearch/JainA07Norm.lean#L38) |
| Nonzero direction · 非零方向的正性 | `Z_positive` | [JainA07Norm.lean#L48](FQHEResearch/JainA07Norm.lean#L48) |
| Six-body normalization · 六体归一化正性 | `six_Z_positive` | [JainA07Norm.lean#L54](FQHEResearch/JainA07Norm.lean#L54) |
| Multiplicity factor · 组合归一化因子 | `normalization_square` | [JainA07Annihilation.lean#L18](FQHEResearch/JainA07Annihilation.lean#L18) |
| Lowering coefficients · 降算符系数 | `lower_coeff` | [JainA07Kernel.lean#L66](FQHEResearch/JainA07Kernel.lean#L66) |
| Highest-weight series · 最高权级数 | `highest_series` | [JainA07Highest.lean#L38](FQHEResearch/JainA07Highest.lean#L38) |
| Highest-weight readout · 最高权读数 | `highest_read` | [JainA07Highest.lean#L46](FQHEResearch/JainA07Highest.lean#L46) |
| Absent six-body term · 低磁通下六体项消失 | `six_absent` | [JainA07Highest.lean#L22](FQHEResearch/JainA07Highest.lean#L22) |
| Six-body exponents · 六体指数 | `label_eq` | [JainA07Orders.lean#L52](FQHEResearch/JainA07Orders.lean#L52) |
| Six-body formula · 六体公式 | `six_formula` | [JainA07Orders.lean#L58](FQHEResearch/JainA07Orders.lean#L58) |
| Six-body order · 六体导数阶数 | `six_order` | [JainA07Orders.lean#L47](FQHEResearch/JainA07Orders.lean#L47) |
| Six-body readout · 六体读数 | `six_readout` | [JainA07Six.lean#L58](FQHEResearch/JainA07Six.lean#L58) |
| Explicit differential · 显式微分算符 | `sixD_eq` | [JainA07Six.lean#L62](FQHEResearch/JainA07Six.lean#L62) |
| Local resolution · 局部分解 | `local_resolution` | [JainA07Section.lean#L22](FQHEResearch/JainA07Section.lean#L22) |
| Contact resolution · 接触分解 | `contact_resolution` | [JainA07Resolution.lean#L44](FQHEResearch/JainA07Resolution.lean#L44) |
| Subset multiplicity · 子集重数 | `multiply_contact` | [JainA07Multiplicity.lean#L24](FQHEResearch/JainA07Multiplicity.lean#L24) |
| Absent annihilator · 湮灭项消失 | `annihilate_absent` | [JainA07Annihilation.lean#L44](FQHEResearch/JainA07Annihilation.lean#L44) |
| Annihilation integral · 湮灭算符积分 | `annihilate_integral` | [JainA07Annihilation.lean#L52](FQHEResearch/JainA07Annihilation.lean#L52) |
| Six-body integral · 六体湮灭积分 | `annihilate_six_integral` | [JainA07Annihilation.lean#L60](FQHEResearch/JainA07Annihilation.lean#L60) |
| Derivative integral · 导数积分 | `derivative_integral` | [JainA07DerivativeIntegral.lean#L47](FQHEResearch/JainA07DerivativeIntegral.lean#L47) |
| Full LLL identity · 整个最低层的恒等式 | `reduced_integral` | [JainA07DerivativeIntegral.lean#L58](FQHEResearch/JainA07DerivativeIntegral.lean#L58) |
| Explicit contact identity · 显式接触恒等式 | `explicit_integral` | [JainA07Explicit.lean#L56](FQHEResearch/JainA07Explicit.lean#L56) |
| Nonzero witness · 非零例证 | `example_ne` | [JainA07Four.lean#L25](FQHEResearch/JainA07Four.lean#L25) |
| Exchange statistics · 交换统计 | `example_stats` | [JainA07Four.lean#L19](FQHEResearch/JainA07Four.lean#L19) |
| Full projector · 完整投影 | `example_full` | [JainA07Four.lean#L37](FQHEResearch/JainA07Four.lean#L37) |
| Reduced projector · 精简投影 | `example_selected` | [JainA07Four.lean#L46](FQHEResearch/JainA07Four.lean#L46) |
| Distinct projectors · 投影不同 | `distinct_projectors` | [JainA07Four.lean#L51](FQHEResearch/JainA07Four.lean#L51) |
| Trace inequality · 迹的严格不等式 | `trace_gap` | [JainA07Trace.lean#L36](FQHEResearch/JainA07Trace.lean#L36) |
| Positive energy sum · 正能量总和 | `positive_trace_gap` | [JainA07Spectrum.lean#L15](FQHEResearch/JainA07Spectrum.lean#L15) |
| Different positive spectra · 正谱不同 | `positive_spectra_ne` | [JainA07Spectrum.lean#L19](FQHEResearch/JainA07Spectrum.lean#L19) |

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

## A09

**Rotational averaging at fixed total degree · 固定总次数的旋转平均**

[Lean · A09](FQHEResearch/Results/A09.lean) · [Paper I](../papers/01-jain.en.md#rotation) · [第一篇](../papers/01-jain.md#rotation)

Rotational averaging of the six-particle test at degree 15p+3 has the same kernel as the original parent at closed shells with n ≥ 3. Four particles use the four-body degree 6p. With h extra flux units, n ≥ 4+5h suffices. At p = 2, N = 6 and one extra flux, the averaged and original kernels have dimensions 36 and 28.

闭壳 n ≥ 3 时，六体固定次数 15p+3 的旋转平均与原母模型等核。四粒子用四体次数 6p。增加 h 个磁通时 n ≥ 4+5h 足够。p = 2、N = 6 且多一个磁通时，两核维数分别为 36 和 28。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Coefficient slice · 系数切片 | `coeff_slice` | [JainA09Slice.lean#L24](FQHEResearch/JainA09Slice.lean#L24) |
| Test vanishing · 检验消失 | `test_zero` | [JainA09Coefficients.lean#L63](FQHEResearch/JainA09Coefficients.lean#L63) |
| Readout kernel · 读出核 | `readout_zero` | [JainA09Readout.lean#L50](FQHEResearch/JainA09Readout.lean#L50) |
| Six-body average · 六体旋转平均 | `six_twirl` | [JainA09Readout.lean#L57](FQHEResearch/JainA09Readout.lean#L57) |
| Rotated pole criterion · 旋转极点判据 | `rotated_pole_iff` | [JainA09Orbit.lean#L47](FQHEResearch/JainA09Orbit.lean#L47) |
| Average quadratic form · 平均二次型 | `twirl_form` | [JainA09Average.lean#L30](FQHEResearch/JainA09Average.lean#L30) |
| Average kernel · 平均算符核 | `twirl_zero` | [JainA09Average.lean#L39](FQHEResearch/JainA09Average.lean#L39) |
| Ladder nonvanishing · 梯算符非零性 | `ladder_nonzero` | [JainA09Ladder.lean#L39](FQHEResearch/JainA09Ladder.lean#L39) |
| Crossing exclusion · 排除跨越 | `crossing_not_highest` | [JainA09Ladder.lean#L54](FQHEResearch/JainA09Ladder.lean#L54) |
| Rotation rule · 旋转规则 | `rotation_rule` | [JainA09Rule.lean#L66](FQHEResearch/JainA09Rule.lean#L66) |
| Four-body allowed space · 四体允许空间 | `four_allowed` | [JainA09First.lean#L37](FQHEResearch/JainA09First.lean#L37) |
| Six-body allowed space · 六体允许空间 | `six_allowed` | [JainA09Allowed.lean#L35](FQHEResearch/JainA09Allowed.lean#L35) |
| Physical flux cap · 物理磁通上界 | `six_cap` | [JainA09Allowed.lean#L43](FQHEResearch/JainA09Allowed.lean#L43) |
| Two spanning directions · 两个生成方向 | `two_directions` | [JainA09Allowed.lean#L50](FQHEResearch/JainA09Allowed.lean#L50) |
| Six-body descent · 六体下降 | `six_jet_H0` | [JainA09Descent.lean#L58](FQHEResearch/JainA09Descent.lean#L58) |
| Six-body zero test · 六体零模检验 | `B6_zero` | [JainA09Sphere.lean#L23](FQHEResearch/JainA09Sphere.lean#L23) |
| Closed six-body kernel · 闭壳六体核 | `closed_six` | [JainA09Sphere.lean#L41](FQHEResearch/JainA09Sphere.lean#L41) |
| Closed four-body kernel · 闭壳四体核 | `closed_four` | [JainA09Sphere.lean#L55](FQHEResearch/JainA09Sphere.lean#L55) |
| Six-body line · 六体唯一线 | `six_line` | [JainA09Sphere.lean#L61](FQHEResearch/JainA09Sphere.lean#L61) |
| Four-body line · 四体唯一线 | `four_line` | [JainA09Sphere.lean#L67](FQHEResearch/JainA09Sphere.lean#L67) |
| Extra-flux kernel · 加磁通核 | `extra` | [JainA09Sphere.lean#L30](FQHEResearch/JainA09Sphere.lean#L30) |
| Multiplet dimension · 多重态维数 | `multiplet_dimension` | [JainA09Multiplets.lean#L27](FQHEResearch/JainA09Multiplets.lean#L27) |
| Adjacent weight counts · 相邻权计数 | `adjacent` | [JainA09Multiplicity.lean#L66](FQHEResearch/JainA09Multiplicity.lean#L66) |
| Slater weight count · Slater 权计数 | `weight_count` | [JainA09SlaterRank.lean#L97](FQHEResearch/JainA09SlaterRank.lean#L97) |
| Example counts · 例中计数 | `example_counts` | [JainA09Numbers.lean#L39](FQHEResearch/JainA09Numbers.lean#L39) |
| Example peaks · 例中最高权数 | `example_peaks` | [JainA09Numbers.lean#L41](FQHEResearch/JainA09Numbers.lean#L41) |
| Higher peak counts · 高阶最高权计数 | `high_counts` | [JainA09Numbers.lean#L26](FQHEResearch/JainA09Numbers.lean#L26) |
| Threshold rank · 阈值秩 | `threshold_rank` | [JainA09Rank.lean#L86](FQHEResearch/JainA09Rank.lean#L86) |
| Rejected space · 排斥空间 | `rejected` | [JainA09LocalCount.lean#L28](FQHEResearch/JainA09LocalCount.lean#L28) |
| Total fermion count · 费米态总数 | `total_fermions` | [JainA09Fermions.lean#L16](FQHEResearch/JainA09Fermions.lean#L16) |
| Closed-shell rank · 闭壳秩 | `closed_rank` | [JainA09Fermions.lean#L40](FQHEResearch/JainA09Fermions.lean#L40) |
| Single-test dimension · 单检验维数 | `single_dimension` | [JainA09Single.lean#L73](FQHEResearch/JainA09Single.lean#L73) |
| Graph evaluation · 图求值 | `graph_value` | [JainA09Value.lean#L37](FQHEResearch/JainA09Value.lean#L37) |
| Third order · 三阶 | `order_three` | [JainA09Counterexample.lean#L18](FQHEResearch/JainA09Counterexample.lean#L18) |
| Spin one · 自旋一 | `spin_one` | [JainA09Counterexample.lean#L30](FQHEResearch/JainA09Counterexample.lean#L30) |
| Counterexample · 反例 | `counterexample` | [JainA09Counterexample.lean#L47](FQHEResearch/JainA09Counterexample.lean#L47) |
| Counts above threshold · 阈值以上计数 | `above_counts` | [JainA09HigherCounts.lean#L60](FQHEResearch/JainA09HigherCounts.lean#L60) |
| One extra flux · 多一个磁通 | `one_extra_flux` | [JainA09Example.lean#L51](FQHEResearch/JainA09Example.lean#L51) |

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

## B03

**Complete single-hole kernel · 单准空穴的全部零模**

[Lean · B03](FQHEResearch/Results/B03.lean) · [Paper III](../papers/02-charged.en.md#singlehole) · [第三篇](../papers/02-charged.md#singlehole)

Both positive Hamiltonians have a 3n-dimensional kernel. The upper-level hole, lower-level hole and exciton-dressed hole give three irreducible angular momentum multiplets of dimensions n+2, n and n−2. The first two span the projected two-level sector. The third is the orthogonal representative of a specific coherent state modulo this sector.

两种正耦合模型的核均为 3n 维。上层空穴、下层空穴与带集体激子的空穴分别给出 n+2、n、n−2 维的不可约角动量多重态。前两支张成两层投影像。第三支由指定相干态减去其在该像上的正交投影得到。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Sphere flux · 球面磁通 | `sphere` | [ChargedB03Labels.lean#L12](FQHEResearch/ChargedB03Labels.lean#L12) |
| Flux formula · 磁通公式 | `sphere_eq` | [ChargedB03Labels.lean#L14](FQHEResearch/ChargedB03Labels.lean#L14) |
| Physical kernel · 物理核 | `kernel` | [ChargedB03Kernel.lean#L11](FQHEResearch/ChargedB03Kernel.lean#L11) |
| Kernel criterion · 核判据 | `kernel_iff` | [ChargedB03Kernel.lean#L19](FQHEResearch/ChargedB03Kernel.lean#L19) |
| Local contact · 局部接触条件 | `kernel_contact` | [ChargedB03Kernel.lean#L25](FQHEResearch/ChargedB03Kernel.lean#L25) |
| Kernel bound · 核维数上界 | `kernel_le` | [ChargedB03Kernel.lean#L35](FQHEResearch/ChargedB03Kernel.lean#L35) |
| Upper-level hole · 上层空穴 | `upperHole` | [ChargedB03Labels.lean#L28](FQHEResearch/ChargedB03Labels.lean#L28) |
| Lower-level hole · 下层空穴 | `lowerHole` | [ChargedB03Labels.lean#L31](FQHEResearch/ChargedB03Labels.lean#L31) |
| Dressed hole · 带激子的空穴 | `dressedHole` | [ChargedB03Dressed.lean#L18](FQHEResearch/ChargedB03Dressed.lean#L18) |
| Coherent input · 相干输入 | `input` | [ChargedB03Dressed.lean#L15](FQHEResearch/ChargedB03Dressed.lean#L15) |
| Pure-level expansion · 纯层展开 | `coherent_pure` | [ChargedB03Coherent.lean#L119](FQHEResearch/ChargedB03Coherent.lean#L119) |
| Upper highest weight · 上层最高权 | `upper_hole` | [ChargedB03Labels.lean#L34](FQHEResearch/ChargedB03Labels.lean#L34) |
| Lower highest weight · 下层最高权 | `lower_hole` | [ChargedB03Labels.lean#L41](FQHEResearch/ChargedB03Labels.lean#L41) |
| Dressed highest weight · 激子支最高权 | `dressed_hole` | [ChargedB03Dressed.lean#L21](FQHEResearch/ChargedB03Dressed.lean#L21) |
| Highest-weight condition · 最高权条件 | `Peak` | [ChargedB03Peaks.lean#L13](FQHEResearch/ChargedB03Peaks.lean#L13) |
| State identification · 物理态识别 | `Identified` | [ChargedB03Complete.lean#L38](FQHEResearch/ChargedB03Complete.lean#L38) |
| Irreducible multiplet · 不可约多重态 | `Multiplet` | [ChargedB03Complete.lean#L24](FQHEResearch/ChargedB03Complete.lean#L24) |
| Sector decomposition · 扇区分解 | `Decomposition` | [ChargedB03Decomposition.lean#L69](FQHEResearch/ChargedB03Decomposition.lean#L69) |
| Complete kernel · 全部零模 | `complete_single_hole` | [ChargedB03Complete.lean#L44](FQHEResearch/ChargedB03Complete.lean#L44) |
| Kernel dimension · 核维数 | `dimension` | [ChargedB03Complete.lean#L56](FQHEResearch/ChargedB03Complete.lean#L56) |
| Reduced kernel · 精简核 | `reducedKernel` | [ChargedB03Reduced.lean#L12](FQHEResearch/ChargedB03Reduced.lean#L12) |
| Kernel equality · 两核相等 | `reduced_eq` | [ChargedB03Reduced.lean#L16](FQHEResearch/ChargedB03Reduced.lean#L16) |
| Reduced dimension · 精简核维数 | `reduced_dimension` | [ChargedB03Reduced.lean#L24](FQHEResearch/ChargedB03Reduced.lean#L24) |
| Reduced multiplets · 精简模型多重态 | `reduced_single_hole` | [ChargedB03Reduced.lean#L31](FQHEResearch/ChargedB03Reduced.lean#L31) |
| Occupation subspace · 占据子空间 | `occupationSpace` | [ChargedB03Occupations.lean#L29](FQHEResearch/ChargedB03Occupations.lean#L29) |
| Two-level inclusion · 两层包含关系 | `occupation_le` | [ChargedB03Occupations.lean#L41](FQHEResearch/ChargedB03Occupations.lean#L41) |
| Rotation invariance · 旋转不变性 | `occupation_invariant` | [ChargedB03Occupations.lean#L82](FQHEResearch/ChargedB03Occupations.lean#L82) |
| Upper occupation · 上层占据 | `upper_occupation` | [ChargedB03OccupationBranches.lean#L14](FQHEResearch/ChargedB03OccupationBranches.lean#L14) |
| Lower occupation · 下层占据 | `lower_occupation` | [ChargedB03OccupationBranches.lean#L21](FQHEResearch/ChargedB03OccupationBranches.lean#L21) |
| Upper branch · 上层分支 | `upper_branch_occupation` | [ChargedB03OccupationBranches.lean#L28](FQHEResearch/ChargedB03OccupationBranches.lean#L28) |
| Lower branch · 下层分支 | `lower_branch_occupation` | [ChargedB03OccupationBranches.lean#L33](FQHEResearch/ChargedB03OccupationBranches.lean#L33) |
| Branch occupations · 三支与占据 | `complete_occupied` | [ChargedB03OccupationBranches.lean#L38](FQHEResearch/ChargedB03OccupationBranches.lean#L38) |
| Ladder endpoints · 梯链端点 | `Peak.endpoints` | [ChargedB03Peaks.lean#L25](FQHEResearch/ChargedB03Peaks.lean#L25) |
| Orthogonality · 正交性 | `Peak.orthogonal` | [ChargedB03Peaks.lean#L48](FQHEResearch/ChargedB03Peaks.lean#L48) |
| Multiplet dimension · 多重态维数 | `Peak.dimension` | [ChargedB03Peaks.lean#L73](FQHEResearch/ChargedB03Peaks.lean#L73) |
| Casimir eigenvalue · Casimir 本征值 | `Peak.casimir` | [ChargedB03Complete.lean#L13](FQHEResearch/ChargedB03Complete.lean#L13) |
| Multiplet construction · 多重态构造 | `Peak.multiplet` | [ChargedB03Complete.lean#L31](FQHEResearch/ChargedB03Complete.lean#L31) |
| Integral for two levels · 两层球面积分 | `projection_two` | [ChargedB03Projection.lean#L13](FQHEResearch/ChargedB03Projection.lean#L13) |
| Physical promoted rows · 升层行的物理条件 | `dressed_physical` | [ChargedB03Projection.lean#L36](FQHEResearch/ChargedB03Projection.lean#L36) |
| Three-level coherent projection · 三层相干投影的球面积分 | `projection_three` | [ChargedB03Projection.lean#L63](FQHEResearch/ChargedB03Projection.lean#L63) |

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

## B05

**Two extra exciton branches · 两条额外激子支**

[Lean · B05](FQHEResearch/Results/B05.lean) · [Paper III](../papers/02-charged.en.md#excitons) · [第三篇](../papers/02-charged.md#excitons)

At one added flux, coherent promotion from the second to the third CF level produces two extra zero-mode multiplets with spins n−2 and n−3. The projected coherent classes are independent modulo the full two-level CF image and span 4n−8 directions. The result counts these two multiplets.

加一个磁通后，从第二层向第三层相干提升得到自旋 n−2、n−3 的两支额外零模多重态。投影相干态在完整两层 CF 像的商中线性无关，共 4n−8 个方向。此结论计数这两支多重态。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Ordinary space · 普通态空间 | `ordinary` | [ChargedB05Ordinary.lean#L13](FQHEResearch/ChargedB05Ordinary.lean#L13) |
| Sector · 扇区 | `sector` | [ChargedB05Sector.lean#L46](FQHEResearch/ChargedB05Sector.lean#L46) |
| Polynomial · 多项式 | `polynomial` | [ChargedB05Sector.lean#L19](FQHEResearch/ChargedB05Sector.lean#L19) |
| Elementary row · 基本行 | `e` | [ChargedB05Promotion.lean#L9](FQHEResearch/ChargedB05Promotion.lean#L9) |
| Second-order row · 二阶行 | `second` | [ChargedB05Chains.lean#L11](FQHEResearch/ChargedB05Chains.lean#L11) |
| Row ratio · 行比值 | `ratio` | [ChargedB05Chains.lean#L14](FQHEResearch/ChargedB05Chains.lean#L14) |
| Third-level spinor · 第三层旋量 | `third` | [ChargedB05Spinor.lean#L50](FQHEResearch/ChargedB05Spinor.lean#L50) |
| First promotion · 第一种提升 | `promote_e` | [ChargedB05Promotion.lean#L38](FQHEResearch/ChargedB05Promotion.lean#L38) |
| Second promotion · 第二种提升 | `promote_second` | [ChargedB05Chains.lean#L17](FQHEResearch/ChargedB05Chains.lean#L17) |
| Coherent state · 相干态 | `coherent` | [ChargedB05Coherence.lean#L11](FQHEResearch/ChargedB05Coherence.lean#L11) |
| Promoted state · 提升态 | `promoted` | [ChargedB05Flux.lean#L9](FQHEResearch/ChargedB05Flux.lean#L9) |
| Integral input · 积分输入 | `IntegralInput` | [ChargedB05Pure.lean#L54](FQHEResearch/ChargedB05Pure.lean#L54) |
| Nonzero normalization · 归一化非零 | `normFactor_ne` | [ChargedB05Integral.lean#L17](FQHEResearch/ChargedB05Integral.lean#L17) |
| A rows · A 行 | `rowsA` | [ChargedB05Sorted.lean#L10](FQHEResearch/ChargedB05Sorted.lean#L10) |
| B rows · B 行 | `rowsB` | [ChargedB05Sorted.lean#L11](FQHEResearch/ChargedB05Sorted.lean#L11) |
| D rows · D 行 | `rowsD` | [ChargedB05Sorted.lean#L12](FQHEResearch/ChargedB05Sorted.lean#L12) |
| Parameter eta · 参数 eta | `eta` | [ChargedB05Special.lean#L11](FQHEResearch/ChargedB05Special.lean#L11) |
| First exciton · 第一激子 | `firstExciton` | [ChargedB05Formula.lean#L8](FQHEResearch/ChargedB05Formula.lean#L8) |
| Second exciton · 第二激子 | `secondExciton` | [ChargedB05Formula.lean#L10](FQHEResearch/ChargedB05Formula.lean#L10) |
| First formula · 第一公式 | `first_formula` | [ChargedB05Formula.lean#L14](FQHEResearch/ChargedB05Formula.lean#L14) |
| Second formula · 第二公式 | `second_formula` | [ChargedB05Formula.lean#L22](FQHEResearch/ChargedB05Formula.lean#L22) |
| Three inputs · 三个输入 | `three_inputs` | [ChargedB05Pure.lean#L68](FQHEResearch/ChargedB05Pure.lean#L68) |
| First peak · 第一最高权态 | `first_peak` | [ChargedB05Branches.lean#L33](FQHEResearch/ChargedB05Branches.lean#L33) |
| Second peak · 第二最高权态 | `second_peak` | [ChargedB05Branches.lean#L43](FQHEResearch/ChargedB05Branches.lean#L43) |
| Highest vector · 最高权向量 | `Peak` | [ChargedB05Peak.lean#L10](FQHEResearch/ChargedB05Peak.lean#L10) |
| Ladder · 降阶链 | `ladder` | [ChargedB05Ladder.lean#L34](FQHEResearch/ChargedB05Ladder.lean#L34) |
| Multiplet span · 多重态张成空间 | `band` | [ChargedB05Band.lean#L10](FQHEResearch/ChargedB05Band.lean#L10) |
| Zero mode · 零模 | `ZeroMode` | [ChargedB05Multiplet.lean#L11](FQHEResearch/ChargedB05Multiplet.lean#L11) |
| Physical multiplet · 物理多重态 | `Multiplet` | [ChargedB05Multiplet.lean#L24](FQHEResearch/ChargedB05Multiplet.lean#L24) |
| Coherent family · 相干态族 | `family` | [ChargedB05Family.lean#L10](FQHEResearch/ChargedB05Family.lean#L10) |
| Orbit · 旋转轨道 | `orbit` | [ChargedB05Orbit.lean#L13](FQHEResearch/ChargedB05Orbit.lean#L13) |
| Orbit class · 轨道商类 | `orbit_mod` | [ChargedB05Orbit.lean#L28](FQHEResearch/ChargedB05Orbit.lean#L28) |
| Even shell state · 偶粒子壳层态 | `EvenState` | [ChargedB05Complete.lean#L12](FQHEResearch/ChargedB05Complete.lean#L12) |
| Two directions · 两个方向 | `Directions` | [ChargedB05Complete.lean#L13](FQHEResearch/ChargedB05Complete.lean#L13) |
| Exciton polynomials · 激子多项式 | `excitons` | [ChargedB05Complete.lean#L15](FQHEResearch/ChargedB05Complete.lean#L15) |
| Quotient classes · 商空间类 | `classes` | [ChargedB05Complete.lean#L19](FQHEResearch/ChargedB05Complete.lean#L19) |
| Two branches · 两条分支 | `TwoBranches` | [ChargedB05Complete.lean#L22](FQHEResearch/ChargedB05Complete.lean#L22) |
| Two extra branches · 两支额外分支 | `two_extra_branches` | [ChargedB05Complete.lean#L37](FQHEResearch/ChargedB05Complete.lean#L37) |
| Ladder termination · 降阶链终止 | `Peak.terminates` | [ChargedB05Ladder.lean#L10](FQHEResearch/ChargedB05Ladder.lean#L10) |
| Casimir eigenvalue · Casimir 本征值 | `Peak.casimir` | [ChargedB05Ladder.lean#L37](FQHEResearch/ChargedB05Ladder.lean#L37) |
| Ladder orthogonality · 降阶态正交 | `Peak.orthogonal` | [ChargedB05Ladder.lean#L42](FQHEResearch/ChargedB05Ladder.lean#L42) |
| Distinct spins · 不同自旋正交 | `Peak.disjoint` | [ChargedB05Ladder.lean#L59](FQHEResearch/ChargedB05Ladder.lean#L59) |
| Band dimension · 多重态维数 | `Peak.band_dimension` | [ChargedB05Band.lean#L23](FQHEResearch/ChargedB05Band.lean#L23) |
| Band invariance · 多重态不变性 | `Peak.band_invariant` | [ChargedB05Band.lean#L47](FQHEResearch/ChargedB05Band.lean#L47) |
| Band irreducibility · 多重态不可约性 | `Peak.band_irreducible` | [ChargedB05Irreducible.lean#L31](FQHEResearch/ChargedB05Irreducible.lean#L31) |
| Band Casimir · 多重态 Casimir | `Peak.band_casimir` | [ChargedB05Band.lean#L29](FQHEResearch/ChargedB05Band.lean#L29) |

## B06

**Exact counts at small sizes · 小尺寸的逐自旋计数**

[Lean · B06](FQHEResearch/Results/B06.lean) · [Paper III](../papers/02-charged.en.md#smallshells) · [第三篇](../papers/02-charged.md#smallshells)

The seven-particle kernel has dimension 10 and the eight-particle kernel dimension 60 for every p ≥ 1. Two-level occupations span 15+24+6 = 45 of the latter. The orthogonal complement carries 2V₂ ⊕ V₁ ⊕ 2V₀, with the quotient map intertwining rotations.

每个 p ≥ 1 下，七粒子核为 10 维，八粒子核为 60 维。后者的两层占据构型张成 15+24+6 = 45 维。正交补为 2V₂ ⊕ V₁ ⊕ 2V₀，商映射保持旋转生成元。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Small-shell statements · 小壳层命题 | `SmallShells` | [ChargedB06Exact.lean#L12](FQHEResearch/ChargedB06Exact.lean#L12) |
| Small-shell results · 小壳层结论 | `small_shells` | [ChargedB06Exact.lean#L35](FQHEResearch/ChargedB06Exact.lean#L35) |
| Seven-particle kernel · 七粒子核 | `seven` | [ChargedB06Counts.lean#L17](FQHEResearch/ChargedB06Counts.lean#L17) |
| Eight-particle kernel · 八粒子核 | `eight` | [ChargedB06Counts.lean#L20](FQHEResearch/ChargedB06Counts.lean#L20) |
| Highest-weight spaces · 最高权空间 | `peaks` | [ChargedB06Peaks.lean#L17](FQHEResearch/ChargedB06Peaks.lean#L17) |
| Spin multiplicity · 自旋重数 | `multiplicity` | [ChargedB06Counts.lean#L23](FQHEResearch/ChargedB06Counts.lean#L23) |
| Spin sum · 自旋直和 | `SpinSum` | [ChargedB06SpinSum.lean#L15](FQHEResearch/ChargedB06SpinSum.lean#L15) |
| Seven-particle dimension · 七粒子维数 | `seven_dimension` | [ChargedB06Counts.lean#L47](FQHEResearch/ChargedB06Counts.lean#L47) |
| Eight-particle dimension · 八粒子维数 | `eight_dimension` | [ChargedB06Counts.lean#L60](FQHEResearch/ChargedB06Counts.lean#L60) |
| Seven-particle decomposition · 七粒子分解 | `seven_decomposition` | [ChargedB06Multiplets.lean#L28](FQHEResearch/ChargedB06Multiplets.lean#L28) |
| Eight-particle decomposition · 八粒子分解 | `eight_decomposition` | [ChargedB06Multiplets.lean#L38](FQHEResearch/ChargedB06Multiplets.lean#L38) |
| CF decomposition · CF 分解 | `cf_decomposition` | [ChargedB06Multiplets.lean#L16](FQHEResearch/ChargedB06Multiplets.lean#L16) |
| CF spins · CF 自旋 | `cf_spins` | [ChargedB06Difference.lean#L19](FQHEResearch/ChargedB06Difference.lean#L19) |
| Remainder · 正交补 | `remainder` | [ChargedB06Difference.lean#L14](FQHEResearch/ChargedB06Difference.lean#L14) |
| Remainder dimension · 正交补维数 | `remainder_dimension` | [ChargedB06Difference.lean#L39](FQHEResearch/ChargedB06Difference.lean#L39) |
| Remainder spins · 正交补自旋 | `remainder_spins` | [ChargedB06Difference.lean#L54](FQHEResearch/ChargedB06Difference.lean#L54) |
| Remainder decomposition · 正交补分解 | `remainder_decomposition` | [ChargedB06Multiplets.lean#L48](FQHEResearch/ChargedB06Multiplets.lean#L48) |
| Quotient space · 商空间 | `quotientSpace` | [ChargedB06Difference.lean#L16](FQHEResearch/ChargedB06Difference.lean#L16) |
| Quotient dimension · 商空间维数 | `quotient_dimension` | [ChargedB06Difference.lean#L45](FQHEResearch/ChargedB06Difference.lean#L45) |
| Class map · 商类映射 | `classMap` | [ChargedB06Quotient.lean#L14](FQHEResearch/ChargedB06Quotient.lean#L14) |
| Class equivalence · 商类等价 | `classEquiv` | [ChargedB06Quotient.lean#L36](FQHEResearch/ChargedB06Quotient.lean#L36) |
| Rotation equivalence · 旋转等价 | `rotation_equiv` | [ChargedB06Quotient.lean#L49](FQHEResearch/ChargedB06Quotient.lean#L49) |
| Leading test criterion · 首项检验判据 | `H0_iff_leading` | [ChargedB06Local.lean#L61](FQHEResearch/ChargedB06Local.lean#L61) |
| Physical criterion · 物理判据 | `physical_iff` | [ChargedB06Peaks.lean#L40](FQHEResearch/ChargedB06Peaks.lean#L40) |
| Peak dimension · 最高权维数 | `peak_dimension` | [ChargedB06Peaks.lean#L60](FQHEResearch/ChargedB06Peaks.lean#L60) |
| Kernel invariance · 核的旋转不变性 | `kernel_invariant` | [ChargedB06Invariant.lean#L61](FQHEResearch/ChargedB06Invariant.lean#L61) |
| Seven-particle spin counts · 七粒子自旋计数 | `seven_spin` | [ChargedB06Counts.lean#L29](FQHEResearch/ChargedB06Counts.lean#L29) |
| Eight-particle spin counts · 八粒子自旋计数 | `eight_spin` | [ChargedB06Counts.lean#L36](FQHEResearch/ChargedB06Counts.lean#L36) |
| Higher spins vanish · 更高自旋消失 | `eight_above` | [ChargedB06Counts.lean#L43](FQHEResearch/ChargedB06Counts.lean#L43) |
| Seven-particle multiplicities · 七粒子重数 | `seven_multiplicities` | [ChargedB06Seven.lean#L34](FQHEResearch/ChargedB06Seven.lean#L34) |
| Eight-particle multiplicities · 八粒子重数 | `eight_multiplicities` | [ChargedB06Eight.lean#L20](FQHEResearch/ChargedB06Eight.lean#L20) |
| CF space · CF 空间 | `cf` | [ChargedB06Ordinary.lean#L17](FQHEResearch/ChargedB06Ordinary.lean#L17) |
| CF inclusion · CF 包含关系 | `cf_le` | [ChargedB06Ordinary.lean#L19](FQHEResearch/ChargedB06Ordinary.lean#L19) |
| CF invariance · CF 旋转不变性 | `cf_invariant` | [ChargedB06Ordinary.lean#L24](FQHEResearch/ChargedB06Ordinary.lean#L24) |
| CF dimension · CF 维数 | `cf_dimension` | [ChargedB06Ordinary.lean#L49](FQHEResearch/ChargedB06Ordinary.lean#L49) |
| CF image · CF 像 | `cf_image` | [ChargedB06Ordinary.lean#L28](FQHEResearch/ChargedB06Ordinary.lean#L28) |
| Ordinary image · 普通态像 | `ordinary_image` | [ChargedB06Ordinary.lean#L36](FQHEResearch/ChargedB06Ordinary.lean#L36) |
| Projected independence · 投影线性无关 | `projected_independent` | [ChargedB06ShellBasis.lean#L88](FQHEResearch/ChargedB06ShellBasis.lean#L88) |
| Occupations exhaust · 占据构型完备 | `occupations_exhaust` | [ChargedB06Occupations.lean#L34](FQHEResearch/ChargedB06Occupations.lean#L34) |
| Occupation dimensions · 占据构型维数 | `occupation_dimensions` | [ChargedB06Occupations.lean#L18](FQHEResearch/ChargedB06Occupations.lean#L18) |
| Lowest image · 最低分支像 | `lowest_image` | [ChargedB06Occupations.lean#L61](FQHEResearch/ChargedB06Occupations.lean#L61) |
| Magnetic count · 磁量子数计数 | `magnetic_count` | [ChargedB06Eigen.lean#L59](FQHEResearch/ChargedB06Eigen.lean#L59) |
| Two-level spins · 两层自旋 | `two_level_spins` | [ChargedB06Character.lean#L33](FQHEResearch/ChargedB06Character.lean#L33) |

## B09

**The last singlet in the eight-electron kernel · 八电子零模空间的最后一个单态**

[Lean · B09](FQHEResearch/Results/B09.lean) · [Paper III](../papers/02-charged.en.md#eightcf) · [第三篇](../papers/02-charged.md#eightcf)

Here N = 8, p = 2 and the effective and electron fluxes are 3 and 17. The space `H 7 17` has eight particle slots. [`shellCut a d`](FQHEResearch/ChargedB09ShellSpan.lean#L17) allows at most a electrons above Λ₁, through Λ<sub>d</sub>. [`jointPhysical`](FQHEResearch/ChargedB09JointWindow.lean#L16) intersects the projected span with the parent kernel. The cutoff 14 represents the unrestricted span exactly. In (X.21) the dimensions grow from 45 to 54, 59 and 60. The corresponding new spins are (0, 1, 2), then 2, then 0. One promotion through Λ₃ saturates the full single-promotion space. Two through Λ₂ supply the final singlet. This is a fixed-size theorem.

固定 N = 8、p = 2，有效磁通和电子磁通分别为 3、17。`H 7 17` 有八个粒子位置。`shellCut a d` 允许至多 a 人升到 Λ₁ 以上，最高至 Λ<sub>d</sub>。`jointPhysical` 把投影像与母模型的核取交。截到第 14 层与不设上限严格等价。式 (X.21) 的维数依次为 45、54、59、60，逐级增加的角动量多重态依次为 (0, 1, 2)、2、0。单人升到 Λ₃ 已经饱和，最后一个单态靠两人升至 Λ₂ 补齐。结论限于该尺寸。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Finite shell cutoff equals unrestricted promotions · 有限层截断与任意升层等价 | `shellCut14_eq_unrestricted` | [ChargedB09ShellSpan.lean#L105](FQHEResearch/ChargedB09ShellSpan.lean#L105) |
| Dimensions 45, 54, 59 and 60 · 四级空间维数 | `original_B09_finite` | [ChargedB09OriginalFinite.lean#L47](FQHEResearch/ChargedB09OriginalFinite.lean#L47) |
| Spin content before promotion · 未升层空间的自旋分解 | `X21_ordinary_spin` | [ChargedB09X21Quotient.lean#L163](FQHEResearch/ChargedB09X21Quotient.lean#L163) |
| First quotient, L = 0, 1, 2 · 第一商空间的自旋 | `X21_first_spin` | [ChargedB09X21Quotient.lean#L88](FQHEResearch/ChargedB09X21Quotient.lean#L88) |
| Second quotient, L = 2 · 第二商空间的自旋 | `X21_second_spin` | [ChargedB09X21Quotient.lean#L112](FQHEResearch/ChargedB09X21Quotient.lean#L112) |
| Final quotient, L = 0 · 末级商空间的单态 | `X21_last_spin` | [ChargedB09X21Quotient.lean#L128](FQHEResearch/ChargedB09X21Quotient.lean#L128) |
| Two filled levels as the unpromoted image · 无升层时的两层像 | `X21Ordinary_eq_shell` | [ChargedB09X21AllRows.lean#L12](FQHEResearch/ChargedB09X21AllRows.lean#L12) |
| Single promotions saturated at Λ₃ · 单人升到 Λ₃ 即饱和 | `X21Single_pure_shell3` | [ChargedB09X21PureShell.lean#L42](FQHEResearch/ChargedB09X21PureShell.lean#L42) |
| Two promotions span the full intersection · 双人升层张成完整交空间 | `X21Double_eq_full` | [ChargedB09X21AllRows.lean#L22](FQHEResearch/ChargedB09X21AllRows.lean#L22) |
| A two-promotion singlet through Λ₂ · 两人升到 Λ₂ 的单态 | `X21_double_singlet_physical` | [ChargedB09OriginalPhysical.lean#L15](FQHEResearch/ChargedB09OriginalPhysical.lean#L15) |
| Physical shell filtration in (X.21) · 式 (X.21) 的逐层物理空间 | `X21_all_rows_physical` | [ChargedB09X21AllRows.lean#L37](FQHEResearch/ChargedB09X21AllRows.lean#L37) |
| Rotation on the quotient · 商空间上的旋转 | `rotation` | [ChargedB09X21Quotient.lean#L152](FQHEResearch/ChargedB09X21Quotient.lean#L152) |

## C01

**Many-hole bound for positive terms · 局域正项的多空穴下界**

[Lean · C01](FQHEResearch/Results/C01.lean) · [Paper III](../papers/02-charged.en.md#support) · [第三篇](../papers/02-charged.md#support)

Fix highest-weight linear conditions independently of flux. Each active condition must annihilate every sufficiently large closed shell. Positive terms on their metric duals and descendants then have a common kernel containing the capped Jain space. At two holes the bound is (9n²−11n+8)/2 for n ≥ 4. At fixed hole number h the liminf of the kernel dimension divided by the two-level image dimension is at least (3/2)^h. Thresholds may depend on the condition and positive couplings may vary with flux.

固定与磁通无关的最高权线性条件。每个条件须在所有充分大的闭壳上有效并湮灭该态。其度量对偶及下降态上的正项共同核包含带次数上界的 Jain 空间。n ≥ 4 时双空穴下界为 (9n²−11n+8)/2。固定空穴数 h 时，核维数与两层像维数之比的下极限至少为 (3/2)^h。各条件可有不同阈值，正耦合可随磁通变化。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Local condition · 局域条件 | `Condition` | [ChargedC01Condition.lean#L13](FQHEResearch/ChargedC01Condition.lean#L13) |
| Representation by a functional · 泛函表示 | `Represents` | [ChargedC01Shell.lean#L18](FQHEResearch/ChargedC01Shell.lean#L18) |
| Admissible direction · 许可方向 | `Admissible` | [ChargedC01Shell.lean#L25](FQHEResearch/ChargedC01Shell.lean#L25) |
| Common kernel · 共同核 | `common` | [ChargedC01Kernel.lean#L14](FQHEResearch/ChargedC01Kernel.lean#L14) |
| Null space · 零空间 | `nullspace` | [ChargedC01Model.lean#L17](FQHEResearch/ChargedC01Model.lean#L17) |
| Positive zero modes · 正项零模 | `zeroModes` | [ChargedC01Model.lean#L28](FQHEResearch/ChargedC01Model.lean#L28) |
| Jain-space inclusion · Jain 空间包含 | `inclusion` | [ChargedC01Model.lean#L21](FQHEResearch/ChargedC01Model.lean#L21) |
| Positive kernel equality · 正项核等式 | `zeroModes_eq` | [ChargedC01Model.lean#L31](FQHEResearch/ChargedC01Model.lean#L31) |
| Jain space in common kernel · Jain 空间在共同核内 | `U_le_common` | [ChargedC01Kernel.lean#L28](FQHEResearch/ChargedC01Kernel.lean#L28) |
| Hamiltonian vanishing · 哈密顿量湮灭 | `U_hamiltonian` | [ChargedC01Kernel.lean#L35](FQHEResearch/ChargedC01Kernel.lean#L35) |
| Common kernel as sector · 共同核等于扇区 | `common_eq_sector` | [ChargedC01Kernel.lean#L22](FQHEResearch/ChargedC01Kernel.lean#L22) |
| Dimension inclusion · 维数包含 | `common_finrank` | [ChargedC01Kernel.lean#L56](FQHEResearch/ChargedC01Kernel.lean#L56) |
| Distinct-point count · 不同点计数 | `distinctCount` | [ChargedC01Count.lean#L10](FQHEResearch/ChargedC01Count.lean#L10) |
| Count formula · 计数公式 | `distinctCount_eq` | [ChargedC01Positive.lean#L12](FQHEResearch/ChargedC01Positive.lean#L12) |
| Independent short family · 独立短族 | `short_family` | [ChargedC01Short.lean#L12](FQHEResearch/ChargedC01Short.lean#L12) |
| Label count · 标号计数 | `label_card` | [ChargedC01Short.lean#L25](FQHEResearch/ChargedC01Short.lean#L25) |
| Many-hole Jain bound · 多空穴 Jain 下界 | `W_bound` | [ChargedC01Count.lean#L35](FQHEResearch/ChargedC01Count.lean#L35) |
| Common-kernel bound · 共同核下界 | `common_bound` | [ChargedC01Count.lean#L43](FQHEResearch/ChargedC01Count.lean#L43) |
| Positive-term bound · 正项下界 | `positive_bound` | [ChargedC01Positive.lean#L24](FQHEResearch/ChargedC01Positive.lean#L24) |
| Many-hole theorem · 多空穴定理 | `many_holes` | [ChargedC01Model.lean#L37](FQHEResearch/ChargedC01Model.lean#L37) |
| Two-hole image bound · 双空穴像下界 | `two_W` | [ChargedC01Two.lean#L17](FQHEResearch/ChargedC01Two.lean#L17) |
| Two-hole capped bound · 双空穴次数截断下界 | `two_capped` | [ChargedC01Two.lean#L23](FQHEResearch/ChargedC01Two.lean#L23) |
| Two-hole common kernel · 双空穴共同核 | `two_common` | [ChargedC01Two.lean#L35](FQHEResearch/ChargedC01Two.lean#L35) |
| Two-hole positive kernel · 双空穴正项核 | `two_positive` | [ChargedC01Two.lean#L39](FQHEResearch/ChargedC01Two.lean#L39) |
| Two-hole theorem · 双空穴定理 | `two_holes` | [ChargedC01Model.lean#L41](FQHEResearch/ChargedC01Model.lean#L41) |
| Count ratio limit · 计数比极限 | `ratio_limit` | [ChargedC01Limit.lean#L39](FQHEResearch/ChargedC01Limit.lean#L39) |
| Common-kernel liminf · 共同核下极限 | `common_liminf` | [ChargedC01Positive.lean#L32](FQHEResearch/ChargedC01Positive.lean#L32) |
| Positive-kernel liminf · 正项核下极限 | `positive_liminf` | [ChargedC01Positive.lean#L39](FQHEResearch/ChargedC01Positive.lean#L39) |
| Fixed-hole bound · 固定空穴下界 | `fixed_holes` | [ChargedC01Model.lean#L46](FQHEResearch/ChargedC01Model.lean#L46) |
| Condition direction · 条件方向 | `direction` | [ChargedC01Condition.lean#L32](FQHEResearch/ChargedC01Condition.lean#L32) |
| Positive term · 正项 | `term` | [ChargedC01Condition.lean#L34](FQHEResearch/ChargedC01Condition.lean#L34) |
| Closed-shell condition · 闭壳条件 | `Closed` | [ChargedC01Condition.lean#L57](FQHEResearch/ChargedC01Condition.lean#L57) |
| Duality identity · 对偶恒等式 | `duality` | [ChargedC01Condition.lean#L36](FQHEResearch/ChargedC01Condition.lean#L36) |
| Functional representation · 泛函表示 | `represents` | [ChargedC01Condition.lean#L49](FQHEResearch/ChargedC01Condition.lean#L49) |
| Admissibility · 许可性 | `admissible` | [ChargedC01Condition.lean#L61](FQHEResearch/ChargedC01Condition.lean#L61) |

## C02

**Degeneracy with signed terms · 允许正负抵消时的简并**

[Lean · C02](FQHEResearch/Results/C02.lean) · [Paper III](../papers/02-charged.en.md#locality) · [第三篇](../papers/02-charged.md#locality)

For a rotationally invariant uniform local rule with fixed cutoffs, each highest-weight matrix entry follows one algebraic branch in flux. If all sufficiently large closed shells are eigenstates, the entire capped Jain space lies in the scalar eigenspace at sufficiently large flux. The resulting one- and two-hole multiplicities are at least 3n and (9n²−11n+8)/2 for sufficiently large n. Couplings may have either sign, and the common energy need not be minimal.

旋转不变且对粒子数均匀的局域规则具有固定截断，每个最高权矩阵元沿同一磁通代数分支。若所有充分大的闭壳都是本征态，则充分大磁通下整个带次数上界的 Jain 空间都在相应标量本征空间中。充分大 n 时单、双空穴简并数至少为 3n、(9n²−11n+8)/2。允许正负耦合，共同能量未必最低。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Algebraic branch · 代数分支 | `Branch` | [ChargedC02Branch.lean#L14](FQHEResearch/ChargedC02Branch.lean#L14) |
| Channel hypothesis · 通道假设 | `AlgebraicChannel` | [ChargedC02Channel.lean#L18](FQHEResearch/ChargedC02Channel.lean#L18) |
| Block hypothesis · 分块假设 | `AlgebraicBlocks` | [ChargedC02Channel.lean#L56](FQHEResearch/ChargedC02Channel.lean#L56) |
| Uniform local rule · 均匀局域规则 | `Rule` | [ChargedC02Rule.lean#L15](FQHEResearch/ChargedC02Rule.lean#L15) |
| Closed-shell blocks · 闭壳分块 | `closed_blocks` | [ChargedC02Shell.lean#L62](FQHEResearch/ChargedC02Shell.lean#L62) |
| Channel transfer · 通道传递 | `channel_transfer` | [ChargedC02Channel.lean#L32](FQHEResearch/ChargedC02Channel.lean#L32) |
| Block transfer · 分块传递 | `blocks_transfer` | [ChargedC02Channel.lean#L59](FQHEResearch/ChargedC02Channel.lean#L59) |
| Independent joined family · 联合独立族 | `joined` | [ChargedC02Union.lean#L19](FQHEResearch/ChargedC02Union.lean#L19) |
| One-hole count · 单空穴计数 | `one_count` | [ChargedC02Counts.lean#L22](FQHEResearch/ChargedC02Counts.lean#L22) |
| Two-hole count · 双空穴计数 | `two_count` | [ChargedC02Counts.lean#L37](FQHEResearch/ChargedC02Counts.lean#L37) |
| Cofinal zeros · 共尾零点 | `eq_zero_of_cofinal` | [ChargedC02Branch.lean#L56](FQHEResearch/ChargedC02Branch.lean#L56) |
| Kernel transfer · 核传递 | `kernel_transfer` | [ChargedC02Matrix.lean#L47](FQHEResearch/ChargedC02Matrix.lean#L47) |
| Hamiltonian · 哈密顿量 | `hamiltonian` | [ChargedC02Rule.lean#L34](FQHEResearch/ChargedC02Rule.lean#L34) |
| Closed-shell eigenstates · 闭壳本征态 | `ClosedEigen` | [ChargedC02Rule.lean#L37](FQHEResearch/ChargedC02Rule.lean#L37) |
| Multiplicity · 本征态数 | `multiplicity` | [ChargedC02Holes.lean#L33](FQHEResearch/ChargedC02Holes.lean#L33) |
| Closed-shell silence · 闭壳局域湮灭 | `closed_silent` | [ChargedC02Rule.lean#L40](FQHEResearch/ChargedC02Rule.lean#L40) |
| Silence at large flux · 大磁通湮灭 | `silent` | [ChargedC02Rule.lean#L46](FQHEResearch/ChargedC02Rule.lean#L46) |
| Termwise vanishing · 逐项消失 | `termwise` | [ChargedC02Rule.lean#L53](FQHEResearch/ChargedC02Rule.lean#L53) |
| Jain-space inclusion · Jain 空间包含 | `inclusion` | [ChargedC02Rule.lean#L73](FQHEResearch/ChargedC02Rule.lean#L73) |
| Fixed-hole bound · 固定空穴下界 | `hole_bound` | [ChargedC02Holes.lean#L36](FQHEResearch/ChargedC02Holes.lean#L36) |
| Many-hole bound · 多空穴下界 | `many_holes` | [ChargedC02Signed.lean#L15](FQHEResearch/ChargedC02Signed.lean#L15) |
| One-hole degeneracy · 单空穴简并 | `one_hole` | [ChargedC02Signed.lean#L23](FQHEResearch/ChargedC02Signed.lean#L23) |
| Two-hole degeneracy · 双空穴简并 | `two_holes` | [ChargedC02Signed.lean#L32](FQHEResearch/ChargedC02Signed.lean#L32) |
| Signed degeneracy · 有符号项简并 | `signed_degeneracy` | [ChargedC02Signed.lean#L39](FQHEResearch/ChargedC02Signed.lean#L39) |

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

## D02

**Exact kernel after elimination · 消元后的精确零模**

[Lean · D02](FQHEResearch/Results/D02.lean) · [Paper IV](../papers/03-schur.en.md#kernel) · [第四篇](../papers/03-schur.md#kernel)

For nonnegative effective flux the static Schur kernel is the full projected two-level CF space. Its dimension is C(2m+4,N) when N ≥ m+4. At closed shells with n ≥ 2 the kernel is one-dimensional, the single-hole kernel has complementary branches of dimensions n and n+2, and the single-quasiparticle kernel vanishes. Added flux d gives C(2n+2d,2d) states when d+2 ≤ n.

有效磁通 m ≥ 0 时，静态 Schur 核等于完整两层 CF 投影像。N ≥ m+4 时维数为 C(2m+4,N)。指定闭壳的核为一维，单空穴核的两支互补，维数为 n 和 n+2，单准粒子核为零。d+2 ≤ n 时加 d 个磁通得到 C(2n+2d,2d) 个态。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Schur kernel · Schur 核 | `all_flux_kernel` | [StaticD02Exact.lean#L12](FQHEResearch/StaticD02Exact.lean#L12) |
| Slice tests · 切片检验 | `slice_tests` | [StaticD02SliceTests.lean#L42](FQHEResearch/StaticD02SliceTests.lean#L42) |
| Entry vanishing · 矩阵元消失 | `entries_vanish` | [StaticD02SliceZero.lean#L55](FQHEResearch/StaticD02SliceZero.lean#L55) |
| Vandermonde extraction · 提取范德蒙德因子 | `extract_J` | [StaticD02Extract.lean#L57](FQHEResearch/StaticD02Extract.lean#L57) |
| Descent · 降阶分解 | `descend` | [StaticD02Powers.lean#L54](FQHEResearch/StaticD02Powers.lean#L54) |
| Product vanishing · 乘积满足消失条件 | `multiply_vanish` | [StaticD02Powers.lean#L44](FQHEResearch/StaticD02Powers.lean#L44) |
| Pair product · 对差乘积 | `delta_product` | [StaticD02Product.lean#L35](FQHEResearch/StaticD02Product.lean#L35) |
| Parent wave function · 母态波函数 | `parent_product` | [StaticD02Product.lean#L51](FQHEResearch/StaticD02Product.lean#L51) |
| Parent injectivity · 母态映射单射 | `parent_injective` | [StaticD02Kernel.lean#L31](FQHEResearch/StaticD02Kernel.lean#L31) |
| Unique factorization · 唯一因子分解 | `factorization_iff` | [StaticD02Exact.lean#L31](FQHEResearch/StaticD02Exact.lean#L31) |
| Parent kernel · 母模型核 | `parent_kernel` | [StaticD02Kernel.lean#L38](FQHEResearch/StaticD02Kernel.lean#L38) |
| Parent rank · 母模型秩 | `parent_rank` | [StaticD02Kernel.lean#L59](FQHEResearch/StaticD02Kernel.lean#L59) |
| Projected kernel · 投影核 | `projected_kernel` | [StaticD02Kernel.lean#L47](FQHEResearch/StaticD02Kernel.lean#L47) |
| Projection overlap · 投影重叠 | `project_overlap` | [StaticD02Projection.lean#L13](FQHEResearch/StaticD02Projection.lean#L13) |
| Coefficient readout · 系数读出 | `read_coeff` | [StaticD02Read.lean#L13](FQHEResearch/StaticD02Read.lean#L13) |
| Readout injectivity · 读出单射 | `read_injective` | [StaticD02Read.lean#L29](FQHEResearch/StaticD02Read.lean#L29) |
| Arbitrary CF projection · 任意 CF 投影 | `arbitrary_projection` | [StaticD02AllRows.lean#L22](FQHEResearch/StaticD02AllRows.lean#L22) |
| Actual projection · 实际投影 | `actual_projection` | [StaticD02Projection.lean#L46](FQHEResearch/StaticD02Projection.lean#L46) |
| CF kernel · CF 核 | `cf_kernel` | [StaticD02CF.lean#L42](FQHEResearch/StaticD02CF.lean#L42) |
| Kernel membership · 核成员判据 | `mem_kernel_iff` | [StaticD02CF.lean#L53](FQHEResearch/StaticD02CF.lean#L53) |
| Canonical projection · 标准投影 | `canonical_projection` | [StaticD02Canonical.lean#L24](FQHEResearch/StaticD02Canonical.lean#L24) |
| Canonical range · 标准像空间 | `canonical_range` | [StaticD02Canonical.lean#L30](FQHEResearch/StaticD02Canonical.lean#L30) |
| Canonical kernel · 标准核 | `canonical_kernel` | [StaticD02Canonical.lean#L40](FQHEResearch/StaticD02Canonical.lean#L40) |
| CF readout kernel · CF 核读出 | `read_cf_kernel` | [StaticD02Exact.lean#L61](FQHEResearch/StaticD02Exact.lean#L61) |
| Readout membership · 读出成员判据 | `read_mem_iff` | [StaticD02Exact.lean#L71](FQHEResearch/StaticD02Exact.lean#L71) |
| Canonical injectivity · 标准映射单射 | `canonical_injective` | [StaticD02Canonical.lean#L44](FQHEResearch/StaticD02Canonical.lean#L44) |
| Canonical rank · 标准像秩 | `canonical_rank` | [StaticD02Canonical.lean#L51](FQHEResearch/StaticD02Canonical.lean#L51) |
| Projected injectivity · 投影单射 | `projected_injective` | [StaticD02Rank.lean#L26](FQHEResearch/StaticD02Rank.lean#L26) |
| Readout kernel · 读出核 | `read_kernel` | [StaticD02Rank.lean#L33](FQHEResearch/StaticD02Rank.lean#L33) |
| Projected rank · 投影像秩 | `projected_rank` | [StaticD02Rank.lean#L46](FQHEResearch/StaticD02Rank.lean#L46) |
| Lower-level decomposition · 下层分解 | `lower_eq` | [StaticD02Orbits.lean#L40](FQHEResearch/StaticD02Orbits.lean#L40) |
| Lower-level rank · 下层秩 | `lower_rank` | [StaticD02Orbits.lean#L43](FQHEResearch/StaticD02Orbits.lean#L43) |
| Upper-level rank · 上层秩 | `upper_rank` | [StaticD02Orbits.lean#L46](FQHEResearch/StaticD02Orbits.lean#L46) |
| Lower-level states · 下层态 | `level_lower` | [StaticD02Orbits.lean#L75](FQHEResearch/StaticD02Orbits.lean#L75) |
| Upper-level states · 上层态 | `level_upper` | [StaticD02Orbits.lean#L80](FQHEResearch/StaticD02Orbits.lean#L80) |
| Orbital state · 轨道态 | `orbit_state` | [StaticD02Determinant.lean#L14](FQHEResearch/StaticD02Determinant.lean#L14) |
| Orbital evaluation · 轨道求值 | `orbit_evaluation` | [StaticD02Determinant.lean#L20](FQHEResearch/StaticD02Determinant.lean#L20) |
| Slater determinant · Slater 行列式 | `slater_det` | [StaticD02Determinant.lean#L30](FQHEResearch/StaticD02Determinant.lean#L30) |
| Projected Slater span · 投影 Slater 张成空间 | `projected_slater_span` | [StaticD02Filled.lean#L30](FQHEResearch/StaticD02Filled.lean#L30) |
| Projected Slater independence · 投影 Slater 线性无关 | `projected_slater_independent` | [StaticD02Filled.lean#L34](FQHEResearch/StaticD02Filled.lean#L34) |
| Filled shell · 满壳层 | `filled_shell` | [StaticD02Filled.lean#L52](FQHEResearch/StaticD02Filled.lean#L52) |
| Occupied labels · 占据标号 | `occupied_iff` | [StaticD02Occupied.lean#L17](FQHEResearch/StaticD02Occupied.lean#L17) |
| Wedge basis action · 外积基作用 | `wedgeBasis_apply` | [StaticD02Occupied.lean#L45](FQHEResearch/StaticD02Occupied.lean#L45) |
| Hole lift · 空穴提升 | `hole_lift` | [StaticD02Determinant.lean#L41](FQHEResearch/StaticD02Determinant.lean#L41) |
| Hole basis action · 空穴基作用 | `holeBasis_apply` | [StaticD02Branches.lean#L17](FQHEResearch/StaticD02Branches.lean#L17) |
| Hole independence · 空穴态线性无关 | `hole_independent` | [StaticD02Branches.lean#L21](FQHEResearch/StaticD02Branches.lean#L21) |
| Hole span · 空穴张成空间 | `hole_span` | [StaticD02Branches.lean#L26](FQHEResearch/StaticD02Branches.lean#L26) |
| Hole branches · 两支空穴 | `hole_branches` | [StaticD02Branches.lean#L50](FQHEResearch/StaticD02Branches.lean#L50) |
| General rank · 一般维数 | `rank_at` | [StaticD02Counts.lean#L11](FQHEResearch/StaticD02Counts.lean#L11) |
| Closed shell · 闭壳唯一性 | `closed_shell` | [StaticD02Counts.lean#L18](FQHEResearch/StaticD02Counts.lean#L18) |
| Single hole · 单空穴计数 | `single_hole` | [StaticD02Counts.lean#L23](FQHEResearch/StaticD02Counts.lean#L23) |
| Single particle · 单准粒子无零模 | `single_particle` | [StaticD02Counts.lean#L33](FQHEResearch/StaticD02Counts.lean#L33) |
| Added flux · 加磁通计数 | `added_flux` | [StaticD02Counts.lean#L42](FQHEResearch/StaticD02Counts.lean#L42) |

## D03

**Nonadditivity at infinite separation · 无限远仍有能量差**

[Lean · D03](FQHEResearch/Results/D03.lean) · [Paper IV](../papers/03-schur.en.md#sphere) · [第四篇](../papers/03-schur.md#sphere)

With five particles fixed, the alternating combination of four normalized opposite-pole expectations of the Moore–Penrose Schur reduction tends to a strictly positive number. The plane pair scale is V<sub>p−1</sub> = 1. For p = 2 the limit equals 54130344250743 / 935358180945625. The proof uses two-level spinor orbitals, full occupation constraints and a finite Gram calculation. This fixed-particle limit gives no bulk-gap estimate.

固定五个粒子，在平面二体赝势 V<sub>p−1</sub> = 1 的标度下，球面两极四个归一化 Moore–Penrose Schur 期望的交替和趋于严格正数。p = 2 时极限为 54130344250743 / 935358180945625。证明由两层自旋子轨道、完整占据约束和有限 Gram 矩阵计算给出。该极限不能用于估计体能隙。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Active pair contact · 活跃二体接触 | `active_pair_jet` | [StaticD03Input.lean#L64](FQHEResearch/StaticD03Input.lean#L64) |
| Pair normalization · 二体归一化 | `pair_unit` | [StaticD03Input.lean#L80](FQHEResearch/StaticD03Input.lean#L80) |
| Inactive triple · 非活跃三体态 | `inactive_triple` | [StaticD03Input.lean#L37](FQHEResearch/StaticD03Input.lean#L37) |
| Inactive pair · 非活跃二体态 | `inactive_pair` | [StaticD03Input.lean#L51](FQHEResearch/StaticD03Input.lean#L51) |
| Zero-energy lift · 零能提升 | `lifted_zero` | [StaticD03Projection.lean#L27](FQHEResearch/StaticD03Projection.lean#L27) |
| Projection of the lift · 提升的投影 | `lifted_project` | [StaticD03Projection.lean#L37](FQHEResearch/StaticD03Projection.lean#L37) |
| Trimer zero mode · 三粒子零模 | `trimer_zero` | [StaticD03NoKernel.lean#L58](FQHEResearch/StaticD03NoKernel.lean#L58) |
| Positive local difference · 局部差严格为正 | `difference_pos` | [StaticD03Poles.lean#L27](FQHEResearch/StaticD03Poles.lean#L27) |
| Positivity for all p · 一般 p 的正性 | `deltaP_pos` | [StaticD03Poles.lean#L40](FQHEResearch/StaticD03Poles.lean#L40) |
| Spinor expansion · 自旋子展开 | `spinor_expansion` | [StaticD03SpinorJet.lean#L35](FQHEResearch/StaticD03SpinorJet.lean#L35) |
| Flux dependence of weights · 权重随磁通的变化 | `weight_flux` | [StaticD03ChartContact.lean#L46](FQHEResearch/StaticD03ChartContact.lean#L46) |
| Planar difference at p = 2 · p = 2 的平面差值 | `planar_difference` | [StaticD03TKPlanar.lean#L45](FQHEResearch/StaticD03TKPlanar.lean#L45) |
| Exact local fraction · 局部精确分数 | `exact_difference` | [StaticD03TKMatch.lean#L43](FQHEResearch/StaticD03TKMatch.lean#L43) |
| Orbital Taylor coefficients · 轨道 Taylor 系数 | `orbital_taylor` | [StaticD03SpinorContact.lean#L16](FQHEResearch/StaticD03SpinorContact.lean#L16) |
| Spherical integral · 球面积分 | `physical_integral` | [StaticD03SpinorContact.lean#L49](FQHEResearch/StaticD03SpinorContact.lean#L49) |
| Lower-level norm · 低层范数 | `lower_mass` | [StaticD03ShellMass.lean#L13](FQHEResearch/StaticD03ShellMass.lean#L13) |
| Upper-level norm · 高层范数 | `upper_mass` | [StaticD03ShellMass.lean#L22](FQHEResearch/StaticD03ShellMass.lean#L22) |
| Upper-level endpoints · 高层端点 | `upper_edge` | [StaticD03ShellMass.lean#L36](FQHEResearch/StaticD03ShellMass.lean#L36) |
| Orthogonality of shells · 层间正交 | `shells_orthogonal` | [StaticD03ShellIntegral.lean#L26](FQHEResearch/StaticD03ShellIntegral.lean#L26) |
| Occupation constraints · 占据约束 | `constraints` | [StaticD03Free.lean#L22](FQHEResearch/StaticD03Free.lean#L22) |
| Coverage of free lifts · 自由提升的完备性 | `free_cover` | [StaticD03Free.lean#L34](FQHEResearch/StaticD03Free.lean#L34) |
| Input normalization · 输入归一化 | `normalization` | [StaticD03Normalization.lean#L19](FQHEResearch/StaticD03Normalization.lean#L19) |
| Positive input norm · 输入范数为正 | `input_positive` | [StaticD03Normalization.lean#L45](FQHEResearch/StaticD03Normalization.lean#L45) |
| Operator variational minimum · 算子变分极小值 | `operator_minimum` | [StaticD03Schur.lean#L55](FQHEResearch/StaticD03Schur.lean#L55) |
| Schur expectation · Schur 期望值 | `schur_value` | [StaticD03Schur.lean#L70](FQHEResearch/StaticD03Schur.lean#L70) |
| Cross-pole decay · 跨极衰减 | `cross_decay` | [StaticD03FluxLimit.lean#L13](FQHEResearch/StaticD03FluxLimit.lean#L13) |
| Limit for the strict block · 正定块的极限 | `strict_limit` | [StaticD03FluxLimit.lean#L21](FQHEResearch/StaticD03FluxLimit.lean#L21) |
| Limit with a zero lift · 有零提升时的极限 | `zero_limit` | [StaticD03FluxLimit.lean#L32](FQHEResearch/StaticD03FluxLimit.lean#L32) |
| Four-term limit · 四项混合差极限 | `mixed_limit` | [StaticD03Difference.lean#L18](FQHEResearch/StaticD03Difference.lean#L18) |
| Opposite-pole nonadditivity · 两极非加和性 | `opposite_poles` | [StaticD03Difference.lean#L43](FQHEResearch/StaticD03Difference.lean#L43) |
| Value at p = 2 · p = 2 的数值 | `tk_fraction` | [StaticD03Difference.lean#L51](FQHEResearch/StaticD03Difference.lean#L51) |
| Opposite poles at p = 2 · p = 2 的两极极限 | `tk_opposite_poles` | [StaticD03Difference.lean#L54](FQHEResearch/StaticD03Difference.lean#L54) |
| Schur limit in sector coordinates · 扇区坐标中的 Schur 极限 | `mixed_schur_limit` | [StaticD03SchurLimit.lean#L21](FQHEResearch/StaticD03SchurLimit.lean#L21) |
| Five-particle Schur limit · 五粒子 Schur 极限 | `five_body_limit` | [StaticD03SchurLimit.lean#L36](FQHEResearch/StaticD03SchurLimit.lean#L36) |
| Exact five-particle limit at p = 2 · p = 2 的五粒子精确极限 | `tk_five_body_limit` | [StaticD03SchurLimit.lean#L42](FQHEResearch/StaticD03SchurLimit.lean#L42) |

## D04

**Persistent connected spectral widths · 不衰减的不可约谱宽**

[Lean · D04](FQHEResearch/Results/D04.lean) · [Paper IV](../papers/03-schur.en.md#plane) · [第四篇](../papers/03-schur.md#plane)

At relative degree M each subset contributes the minimum of its contact energy over [lifts of the given LLL vector](FQHEResearch/StaticD05Relative.lean#L58). The [connected form](FQHEResearch/StaticD05Sector.lean#L25) uses inclusion and exclusion over subsets of size at least two. The [width](FQHEResearch/StaticD05Sector.lean#L34) is the supremum minus the infimum on unit relative states with exchange sign (−1)^(p−1). In (D.2) the [contact](FQHEResearch/StaticD05Contact.lean#L53) has prefactor [`planeWeight p`](FQHEResearch/StaticD01Weights.lean#L12) divided by two, or (p−1)!/2^(p−1). [D05](#d05) and [D06](#d06) use the same normalization.

在相对次数 M 固定时，对每个粒子子集，在给定 LLL 分量的所有提升中极小化接触能。对至少两人的各子集作容斥得到不可约项。交换符号取 (−1)^(p−1)，在归一化相对态上以期望值的上确界减下确界定义谱宽。式 (D.2) 的接触积分系数为 `planeWeight p` 的一半，即 (p−1)!/2^(p−1)。[D05](#d05)、[D06](#d06) 沿用这一归一化。

As M grows, the five-body width has lower limit at least δₚ > 0 for p ≥ 1. The four-body lower limit is positive for p ≥ 3. At p = 2 the five-body width is strictly greater than 5787/100000 for every M ≥ 200. These widths describe the statically eliminated blocks. They give no many-body gap bound.

当 M 增大时，p ≥ 1 的五体谱宽下极限至少为 δₚ > 0，p ≥ 3 的四体谱宽下极限也严格为正。p = 2 时，对每个 M ≥ 200，五体谱宽严格大于 5787/100000。这里研究静态消元后各不可约块的谱宽，不能据此推出多体能隙。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Five-body lower limit · 五体谱宽下极限 | `d04_original_five` | [StaticD04Original.lean#L52](FQHEResearch/StaticD04Original.lean#L52) |
| Four-body lower limit · 四体谱宽下极限 | `d04_original_four` | [StaticD04Original.lean#L59](FQHEResearch/StaticD04Original.lean#L59) |
| TK bound for M ≥ 200 · M ≥ 200 的 TK 下界 | `d04_original_tk` | [StaticD04Original.lean#L77](FQHEResearch/StaticD04Original.lean#L77) |
| Half-width bound after any scalar shift · 任意常数平移后的半谱宽下界 | `d04_scalar_shift_half_width` | [StaticD04Original.lean#L18](FQHEResearch/StaticD04Original.lean#L18) |
| Four-body lower bound at p = 3 · p = 3 的四体下界 | `d04_original_four_three` | [StaticD04Original.lean#L65](FQHEResearch/StaticD04Original.lean#L65) |
| Four-body lower bound at p = 4 · p = 4 的四体下界 | `d04_original_four_four` | [StaticD04Original.lean#L71](FQHEResearch/StaticD04Original.lean#L71) |
| Identification with the polar defect · 五体常数与极点缺陷的对应 | `d04_five_delta_eq_pole` | [StaticD04Original.lean#L44](FQHEResearch/StaticD04Original.lean#L44) |
| Asymptotic estimate using the chart constant · 坐标图常数给出的五体估计 | `d04_five_exact_liminf` | [StaticD04FiveExactLiminf.lean#L11](FQHEResearch/StaticD04FiveExactLiminf.lean#L11) |
| Asymptotic four-body estimate · 四体渐近估计 | `d04_four_exact_liminf` | [StaticD04FourExactLiminf.lean#L20](FQHEResearch/StaticD04FourExactLiminf.lean#L20) |
| Finite-threshold TK estimate · TK 有限阈值估计 | `tk_width_200_original` | [StaticD04TKWidth200.lean#L44](FQHEResearch/StaticD04TKWidth200.lean#L44) |
| Upper estimate on the four-body average · 四体平均的上界 | `tk_four_average_upper` | [StaticD04TKFiveFourUpper.lean#L70](FQHEResearch/StaticD04TKFiveFourUpper.lean#L70) |
| Fixed lift for a four-particle subset · 四粒子子集的指定提升 | `tk_four_subset_fixed_lift` | [StaticD04TKContainedTripleLift.lean#L60](FQHEResearch/StaticD04TKContainedTripleLift.lean#L60) |
| Zero connected expectation at large M · 大 M 时连通项期望值为零的试探态 | `delta5_all_large_null` | [StaticD04FiveAllDegreeNull.lean#L72](FQHEResearch/StaticD04FiveAllDegreeNull.lean#L72) |
| Strict bound with arbitrary positive tolerance · 任意正误差下的严格五体下界 | `d04_five_exact_strict_liminf` | [StaticD04FourExactLiminf.lean#L42](FQHEResearch/StaticD04FourExactLiminf.lean#L42) |
| Unit sphere in the physical relative sector · 物理相对扇区的单位球 | `units_eq` | [StaticD05GaussianFive.lean#L52](FQHEResearch/StaticD05GaussianFive.lean#L52) |
| Five-body inclusion and exclusion · 五体连通项的容斥展开 | `all_connected_five_averages` | [StaticD04FiveAllConnected.lean#L16](FQHEResearch/StaticD04FiveAllConnected.lean#L16) |
| Normalization of the TK trial vector · TK 试探态归一化 | `tk_trial_unit_at_gate` | [StaticD04TKWidth200.lean#L28](FQHEResearch/StaticD04TKWidth200.lean#L28) |
| Width bounds an expectation difference · 谱宽控制期望值之差 | `all_width_ge_difference` | [StaticD04AllPWidthBounded.lean#L69](FQHEResearch/StaticD04AllPWidthBounded.lean#L69) |
| Exact difference of the local minima · 局域极小值的精确差 | `exact_five_local_minimum_gap` | [StaticD04FiveExactMinGap.lean#L55](FQHEResearch/StaticD04FiveExactMinGap.lean#L55) |
| Four-body constant in the D06 convention · D06 约定下的四体常数 | `four_delta_eq_d06` | [StaticD04FourDeltaD06Binding.lean#L47](FQHEResearch/StaticD04FourDeltaD06Binding.lean#L47) |
| Rational form of the TK defect · TK 缺陷的有理数表达式 | `tk_general_delta_fraction` | [StaticD04TKWidth200.lean#L13](FQHEResearch/StaticD04TKWidth200.lean#L13) |
| Lower estimate on the five-body average · 五体平均下界 | `tk_full_average_lower` | [StaticD04TKFiveFullLower.lean#L43](FQHEResearch/StaticD04TKFiveFullLower.lean#L43) |
| Lower estimate on the three-body average · 三体平均下界 | `tk_triple_average_lower` | [StaticD04TKFiveTripleLower.lean#L41](FQHEResearch/StaticD04TKFiveTripleLower.lean#L41) |
| Pair projection across clusters · 跨团簇的粒子对投影估计 | `exact_pair_band_cross` | [StaticD04TKPhysicalCrossWindow.lean#L12](FQHEResearch/StaticD04TKPhysicalCrossWindow.lean#L12) |
| Cross-cluster TK contact · 跨团簇的 TK 接触项 | `five_tk_cross_contact` | [StaticD04TKPhysicalCrossWindow.lean#L80](FQHEResearch/StaticD04TKPhysicalCrossWindow.lean#L80) |
| TK contact controlled by a finite pair window · 有限二体窗口控制 TK 接触项 | `tk_sharp_contact_window` | [StaticD04TKSharpContact.lean#L74](FQHEResearch/StaticD04TKSharpContact.lean#L74) |
| Relative degree of the trial state · 试探态的相对次数 | `five_trial_relative` | [StaticD05FivePhysicalTrial.lean#L25](FQHEResearch/StaticD05FivePhysicalTrial.lean#L25) |
| Exchange symmetry of the trial state · 试探态的交换对称性 | `five_trial_physical` | [StaticD05FivePhysicalTrial.lean#L29](FQHEResearch/StaticD05FivePhysicalTrial.lean#L29) |

## D05

**First body order with persistent width · 谱宽不衰减的最低体数**

[Lean · D05](FQHEResearch/Results/D05.lean) · [Paper IV](../papers/03-schur.en.md#threshold) · [第四篇](../papers/03-schur.md#threshold)

Use the [D04](#d04) sector and normalization. [`persistent p n`](FQHEResearch/StaticD05Sector.lean#L36) means that the n-body width does not tend to zero as M → ∞. The two- and three-body connected terms vanish for M ≥ p−1 and M ≥ 3p+8, respectively. For p = 1, 2 the four-body form decays exponentially on the unit sector. The least persistent order is five for p = 1, 2 and four for p ≥ 3.

沿用 [D04](#d04) 的扇区与归一化。`persistent p n` 表示当 M 趋于无穷时，n 体谱宽不趋于零。二体、三体不可约项分别在 M ≥ p−1、M ≥ 3p+8 时恒为零。对 p = 1、2，四体项在单位扇区上指数衰减。因此，最低不衰减体数对 p = 1、2 为五，对 p ≥ 3 为四。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Eventual positive five-body expectation · 五体试探期望值的正下界 | `five_connected_positive_eventually` | [StaticD05FirstFiveOriginal.lean#L15](FQHEResearch/StaticD05FirstFiveOriginal.lean#L15) |
| Persistent width at order five · 五体谱宽不衰减 | `five_width_persistent` | [StaticD05FirstFiveOriginal.lean#L28](FQHEResearch/StaticD05FirstFiveOriginal.lean#L28) |
| Order five is minimal for p = 1, 2 · p = 1、2 的最低体数为五 | `first_five` | [StaticD05FirstFiveOriginal.lean#L50](FQHEResearch/StaticD05FirstFiveOriginal.lean#L50) |
| First persistent order for every p ≥ 1 · 任意 p ≥ 1 的最低不衰减体数 | `first_order_original` | [StaticD05FirstFiveOriginal.lean#L57](FQHEResearch/StaticD05FirstFiveOriginal.lean#L57) |
| Two-body cutoff · 二体截断 | `two_cutoff` | [StaticD05FirstFour.lean#L18](FQHEResearch/StaticD05FirstFour.lean#L18) |
| Three-body cutoff at 3p+8 · 三体截断阈值 3p+8 | `three_cutoff` | [StaticD05FirstFour.lean#L22](FQHEResearch/StaticD05FirstFour.lean#L22) |
| Exponential bound for four particles · 四体指数衰减上界 | `four_exponential` | [StaticD05FirstFour.lean#L26](FQHEResearch/StaticD05FirstFour.lean#L26) |
| All lower orders have vanishing widths · 更低体数的谱宽均趋于零 | `below_first` | [StaticD05FirstFour.lean#L46](FQHEResearch/StaticD05FirstFour.lean#L46) |
| Order four is minimal for p ≥ 3 · p ≥ 3 的最低体数为四 | `first_four` | [StaticD05FirstFour.lean#L62](FQHEResearch/StaticD05FirstFour.lean#L62) |
| Variational lower bound on five-body width · 五体谱宽的变分下界 | `five_width_ge_difference` | [StaticD05FiveWidthBounded.lean#L62](FQHEResearch/StaticD05FiveWidthBounded.lean#L62) |

## D06

**Parity limits for the four-body width · 四体谱宽的奇偶极限**

[Lean · D06](FQHEResearch/Results/D06.lean) · [Paper IV](../papers/03-schur.en.md#widths) · [第四篇](../papers/03-schur.md#widths)

For p ≥ 3 take M = 2n+ε with ε = 0 or 1. The [finite pair set](FQHEResearch/StaticD06Candidates.lean#L14) has 0 ≤ j ≤ k ≤ p−1, both indices of parity p−1. Equal indices occur only for ε = 0. The maximum of the scaled pair excess on this set is the limit of the [D04](#d04) four-body width. The declaration `sector_width` identifies the common width with the planar one for M ≥ p. At p = 4 (filling 2/9), the even and odd limits are 19684/39429 and 5453/217646.

取 p ≥ 3、M = 2n+ε，ε 为 0 或 1。有限粒子对集合满足 0 ≤ j ≤ k ≤ p−1，两个指标均与 p−1 同奇偶，只有 ε = 0 时可以相等。两对粒子的超额能量按式 (D.2) 归一化后，在该集合上的最大值就是 [D04](#d04) 四体谱宽的子列极限。`sector_width` 在 M ≥ p 时把共用的谱宽定义与平面计算对接。p = 4 即填充 2/9 时，偶数、奇数两列极限分别为 19684/39429 与 5453/217646。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Planar contact in oscillator coordinates · 振子坐标下的平面接触项 | `planar_eq` | [StaticD06JetChannels.lean#L50](FQHEResearch/StaticD06JetChannels.lean#L50) |
| Four-body connected form in those coordinates · 振子坐标下的四体连通项 | `planar_four_eq` | [StaticD06Theorem.lean#L25](FQHEResearch/StaticD06Theorem.lean#L25) |
| Pair energy in one derivative channel · 单个导数通道的二体能量 | `pair_contact` | [StaticD06Jets.lean#L56](FQHEResearch/StaticD06Jets.lean#L56) |
| Pair cutoff at j ≥ p · j ≥ p 的二体截断 | `pair_cutoff` | [StaticD06Jets.lean#L61](FQHEResearch/StaticD06Jets.lean#L61) |
| Local excess for one pair of channels · 给定两通道的局域超额能量 | `local_value` | [StaticD06Local.lean#L82](FQHEResearch/StaticD06Local.lean#L82) |
| Vanishing excess at k ≥ p · k ≥ p 时超额项为零 | `local_cutoff` | [StaticD06Local.lean#L70](FQHEResearch/StaticD06Local.lean#L70) |
| Excess for one matching · 一种配对的超额项 | `matching_value` | [StaticD06Simultaneous.lean#L47](FQHEResearch/StaticD06Simultaneous.lean#L47) |
| Width of the separated form · 分离形式的谱宽 | `separated_width` | [StaticD06Reduction.lean#L32](FQHEResearch/StaticD06Reduction.lean#L32) |
| Error after connected subtraction · 连通项相减后的误差 | `connected_difference` | [StaticD06CancelOsc.lean#L62](FQHEResearch/StaticD06CancelOsc.lean#L62) |
| Oscillator comparison bound · 振子表示的比较估计 | `comparison_osc` | [StaticD06Estimate.lean#L27](FQHEResearch/StaticD06Estimate.lean#L27) |
| Comparison for all sufficiently large M · 充分大 M 的比较估计 | `eventual_comparison` | [StaticD06Estimate.lean#L40](FQHEResearch/StaticD06Estimate.lean#L40) |
| Approximation of the planar value set · 平面期望值集合的逼近 | `planar_approx` | [StaticD06Theorem.lean#L32](FQHEResearch/StaticD06Theorem.lean#L32) |
| Finite maximization · 有限集上的最大值 | `prediction_finite` | [StaticD06Candidates.lean#L52](FQHEResearch/StaticD06Candidates.lean#L52) |
| Limit from the finite pair problem · 有限粒子对问题给出的极限 | `finite_pair_limits` | [StaticD06Theorem.lean#L56](FQHEResearch/StaticD06Theorem.lean#L56) |
| Even and odd planar limits · 平面模型的奇偶极限 | `planar_limits` | [StaticD06Theorem.lean#L50](FQHEResearch/StaticD06Theorem.lean#L50) |
| Planar limits at 2/9 · 2/9 的平面极限 | `planar_two_ninths` | [StaticD06Theorem.lean#L63](FQHEResearch/StaticD06Theorem.lean#L63) |
| Two equal pair channels at 2/9 · 2/9 的相同二体通道 | `two_ninths_equal` | [StaticD06TwoNinths.lean#L18](FQHEResearch/StaticD06TwoNinths.lean#L18) |
| Two different pair channels at 2/9 · 2/9 的不同二体通道 | `two_ninths_mixed` | [StaticD06TwoNinths.lean#L24](FQHEResearch/StaticD06TwoNinths.lean#L24) |
| Even value at 2/9 · 2/9 偶数 M 的数值 | `two_ninths_even` | [StaticD06TwoNinths.lean#L36](FQHEResearch/StaticD06TwoNinths.lean#L36) |
| Odd value at 2/9 · 2/9 奇数 M 的数值 | `two_ninths_odd` | [StaticD06TwoNinths.lean#L47](FQHEResearch/StaticD06TwoNinths.lean#L47) |
| Both values at p = 3 · p = 3 的两个值 | `predictions_three` | [StaticD06Table.lean#L20](FQHEResearch/StaticD06Table.lean#L20) |
| Both values at p = 5 · p = 5 的两个值 | `predictions_five` | [StaticD06Table.lean#L27](FQHEResearch/StaticD06Table.lean#L27) |
| Both values at p = 6 · p = 6 的两个值 | `predictions_six` | [StaticD06Table.lean#L34](FQHEResearch/StaticD06Table.lean#L34) |
| Odd p ≥ 7 · 不小于 7 的奇数 p | `predictions_odd` | [StaticD06Table.lean#L57](FQHEResearch/StaticD06Table.lean#L57) |
| Even p ≥ 8 · 不小于 8 的偶数 p | `predictions_even` | [StaticD06Table.lean#L65](FQHEResearch/StaticD06Table.lean#L65) |
| Integral definition of a pair contact · 二体接触的积分定义 | `contact_integral` | [StaticD06Integral.lean#L43](FQHEResearch/StaticD06Integral.lean#L43) |
| Integral and planar connected forms · 积分表示与平面四体连通项 | `integral_four_eq` | [StaticD06Bridge.lean#L15](FQHEResearch/StaticD06Bridge.lean#L15) |
| Gaussian measure and Fock norm · 高斯测度与 Fock 范数 | `gaussian_mass` | [StaticD06Bridge.lean#L30](FQHEResearch/StaticD06Bridge.lean#L30) |
| Unit-sector values from the integral · 积分表示的单位扇区取值 | `integral_values` | [StaticD06Bridge.lean#L52](FQHEResearch/StaticD06Bridge.lean#L52) |
| Width in the integral convention · 积分约定下的谱宽 | `integral_width` | [StaticD06Bridge.lean#L62](FQHEResearch/StaticD06Bridge.lean#L62) |
| Shared sector width in D04–D06 · D04–D06 共用的扇区谱宽 | `sector_width` | [StaticD06Bridge.lean#L67](FQHEResearch/StaticD06Bridge.lean#L67) |
| Limit in either parity class · 指定奇偶子列的极限 | `integral_parity` | [StaticD06IntegralLimits.lean#L13](FQHEResearch/StaticD06IntegralLimits.lean#L13) |
| Both integral limits · 积分谱宽的两个极限 | `integral_limits` | [StaticD06IntegralLimits.lean#L20](FQHEResearch/StaticD06IntegralLimits.lean#L20) |
| Integral limits at 2/9 · 2/9 的积分谱宽极限 | `integral_two_ninths` | [StaticD06IntegralLimits.lean#L28](FQHEResearch/StaticD06IntegralLimits.lean#L28) |
| Finite pair formula for the physical width · 物理谱宽的有限粒子对公式 | `four_body_limit` | [StaticD06IntegralLimits.lean#L35](FQHEResearch/StaticD06IntegralLimits.lean#L35) |
| Both physical limits at 2/9 · 2/9 的两个物理谱宽极限 | `four_body_two_ninths` | [StaticD06IntegralLimits.lean#L43](FQHEResearch/StaticD06IntegralLimits.lean#L43) |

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

## E02

**Exact counting at bosonic 1/2 · 玻色 1/2 的等号**

[Lean · E02](FQHEResearch/Results/E02.lean) · [Paper X](../papers/08-laughlin-oes.en.md#bosons) · [第十篇](../papers/08-laughlin-oes.md#bosons)

At filling 1/2 the rank in each block equals the smaller of the two partition counts. Reversing the cut if necessary puts the shorter window on the row side. Transposing the partitions on the other side gives a positive definite Schur minor with a Gram factorization. Nonzero row and column weights preserve the rank and the number of nonzero singular values.

在填充数 1/2 下，逐块秩等于两侧分拆数的较小者。必要时反向切割，使较短的轨道窗口对应行。在另一侧转置分拆，所得 Schur 子矩阵正定，并具有 Gram 分解。非零行权和列权保持矩阵秩与非零奇异值个数。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Gram factor · Gram 分解 | `gram_factor` | [LaughlinE02Gram.lean#L81](FQHEResearch/LaughlinE02Gram.lean#L81) |
| Strict positivity · 严格正性 | `gram_positive` | [LaughlinE02Equality.lean#L15](FQHEResearch/LaughlinE02Equality.lean#L15) |
| Gram rank · Gram 秩 | `gram_rank` | [LaughlinE02Equality.lean#L25](FQHEResearch/LaughlinE02Equality.lean#L25) |
| Short-side rank · 短侧秩 | `block_rank_short` | [LaughlinE02Equality.lean#L39](FQHEResearch/LaughlinE02Equality.lean#L39) |
| Every block rank · 全部分块秩 | `block_rank_eq` | [LaughlinE02Equality.lean#L47](FQHEResearch/LaughlinE02Equality.lean#L47) |
| Amplitude rank · 振幅秩 | `amplitudes_rank_eq` | [LaughlinE02Equality.lean#L57](FQHEResearch/LaughlinE02Equality.lean#L57) |
| Density rank · 密度矩阵秩 | `density_rank_eq` | [LaughlinE02Equality.lean#L63](FQHEResearch/LaughlinE02Equality.lean#L63) |
| Singular count · 奇异值计数 | `singular_count_eq` | [LaughlinE02Complete.lean#L37](FQHEResearch/LaughlinE02Complete.lean#L37) |
| Schur determinant · Schur 行列式 | `schur_det` | [LaughlinE02Schur.lean#L45](FQHEResearch/LaughlinE02Schur.lean#L45) |
| Schur window rank · Schur 窗口秩 | `schur_rank` | [LaughlinE02Basis.lean#L53](FQHEResearch/LaughlinE02Basis.lean#L53) |
| Schur reconstruction · Schur 重构 | `schur_reconstruct` | [LaughlinE02Coordinates.lean#L40](FQHEResearch/LaughlinE02Coordinates.lean#L40) |
| Unique coordinates · 坐标唯一性 | `schur_unique` | [LaughlinE02Coordinates.lean#L45](FQHEResearch/LaughlinE02Coordinates.lean#L45) |
| Full reconstruction · 全空间重构 | `full_reconstruct` | [LaughlinE02Full.lean#L37](FQHEResearch/LaughlinE02Full.lean#L37) |
| Coordinate restriction · 坐标限制 | `coordinates_submatrix` | [LaughlinE02Full.lean#L56](FQHEResearch/LaughlinE02Full.lean#L56) |
| Coordinate rank · 坐标秩 | `coordinates_rank` | [LaughlinE02Full.lean#L70](FQHEResearch/LaughlinE02Full.lean#L70) |
| Transposed labels · 转置标号单射 | `transposeLabel_injective` | [LaughlinE02Transposed.lean#L16](FQHEResearch/LaughlinE02Transposed.lean#L16) |
| Full-space minor · 全空间子矩阵 | `schurMinor_full` | [LaughlinE02Full.lean#L79](FQHEResearch/LaughlinE02Full.lean#L79) |
| Gram identity · Gram 恒等式 | `schur_gram` | [LaughlinE02Positive.lean#L28](FQHEResearch/LaughlinE02Positive.lean#L28) |
| Positive quadratic form · 正二次型 | `schur_positive` | [LaughlinE02Positive.lean#L54](FQHEResearch/LaughlinE02Positive.lean#L54) |
| Positive definite minor · 正定子矩阵 | `schur_posDef` | [LaughlinE02Complete.lean#L14](FQHEResearch/LaughlinE02Complete.lean#L14) |
| Either-side Gram minor · 双侧择一正定子矩阵 | `transposed_gram` | [LaughlinE02Complete.lean#L22](FQHEResearch/LaughlinE02Complete.lean#L22) |

## E03

**Exact counting at fermionic 1/3 · 费米 1/3 的等号**

[Lean · E03](FQHEResearch/Results/E03.lean) · [Paper X](../papers/08-laughlin-oes.en.md#fermions) · [第十篇](../papers/08-laughlin-oes.md#fermions)

At filling 1/3 every block saturates the partition bound at any single orbital cut. For N = a+b ≥ 1, the transposed rectangles have A = N−1+a and B = N−1+b. A quotient-ring recursion gives the lower bound needed to show that the ranks over 0 ≤ d ≤ ab sum to C(a+b,a). The count also holds for nonzero singular values after nonzero row and column rescaling.

在填充数 1/3 下，任意单次轨道切割的每个分块都达到分拆计数上界。令 N = a+b ≥ 1，互为转置的矩形对应 A = N−1+a、B = N−1+b。商环递推给出所需下界，证明 0 ≤ d ≤ ab 上各块秩之和为 C(a+b,a)。任意非零行列缩放后，非零奇异值总数仍相同。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Colon ideal · 冒号理想 | `colon` | [LaughlinE03Colon.lean#L43](FQHEResearch/LaughlinE03Colon.lean#L43) |
| Hilbert recursion · Hilbert 递推 | `H_rec` | [LaughlinE03Recursion.lean#L30](FQHEResearch/LaughlinE03Recursion.lean#L30) |
| Hilbert lower bound · Hilbert 函数下界 | `hilbert_bound` | [LaughlinE03Choose.lean#L39](FQHEResearch/LaughlinE03Choose.lean#L39) |
| Matched bound · 匹配下界 | `matched_bound` | [LaughlinE03Choose.lean#L67](FQHEResearch/LaughlinE03Choose.lean#L67) |
| Prefix vanishing · 前缀消失 | `prefix_vanish` | [LaughlinE03Vanish.lean#L52](FQHEResearch/LaughlinE03Vanish.lean#L52) |
| Grid lower bound · 网格下界 | `grid_lower` | [LaughlinE03Recover.lean#L67](FQHEResearch/LaughlinE03Recover.lean#L67) |
| Confluent determinant · 合流行列式 | `confluent_det` | [LaughlinE03Newton.lean#L68](FQHEResearch/LaughlinE03Newton.lean#L68) |
| de Bruijn identity · de Bruijn 恒等式 | `deBruijn` | [LaughlinE03DeBruijn.lean#L32](FQHEResearch/LaughlinE03DeBruijn.lean#L32) |
| Basis moments · 基的矩 | `basisMoment` | [LaughlinE03Kernel.lean#L16](FQHEResearch/LaughlinE03Kernel.lean#L16) |
| Grid realization · 网格实现 | `realization` | [LaughlinE03Realization.lean#L29](FQHEResearch/LaughlinE03Realization.lean#L29) |
| Grid in row space · 网格位于行空间 | `grid_in_rows` | [LaughlinE03Projection.lean#L26](FQHEResearch/LaughlinE03Projection.lean#L26) |
| Total lower bound · 总秩下界 | `matched_total_lower` | [LaughlinE03Projection.lean#L46](FQHEResearch/LaughlinE03Projection.lean#L46) |
| Matched total · 匹配总秩 | `matched_total` | [LaughlinE03Matched.lean#L34](FQHEResearch/LaughlinE03Matched.lean#L34) |
| Matched Hilbert dimension · 匹配 Hilbert 维数 | `matched_hilbert` | [LaughlinE03Total.lean#L40](FQHEResearch/LaughlinE03Total.lean#L40) |
| Offset rank · 偏移分块秩 | `matched_offset` | [LaughlinE03Total.lean#L13](FQHEResearch/LaughlinE03Total.lean#L13) |
| Total rank · 总秩 | `total_rank` | [LaughlinE03Total.lean#L64](FQHEResearch/LaughlinE03Total.lean#L64) |
| Top coefficient · 最高系数 | `freeze_top` | [LaughlinE03Top.lean#L46](FQHEResearch/LaughlinE03Top.lean#L46) |
| Frozen rank bound · 冻结秩界 | `freeze_rank` | [LaughlinE03Freeze.lean#L66](FQHEResearch/LaughlinE03Freeze.lean#L66) |
| Short-side rank · 短侧秩 | `block_rank_short` | [LaughlinE03Cut.lean#L22](FQHEResearch/LaughlinE03Cut.lean#L22) |
| Every block rank · 全部分块秩 | `block_rank_eq` | [LaughlinE03Cut.lean#L56](FQHEResearch/LaughlinE03Cut.lean#L56) |
| Occupation rank · 占据矩阵秩 | `occupation_rank_eq` | [LaughlinE03Physical.lean#L13](FQHEResearch/LaughlinE03Physical.lean#L13) |
| Amplitude rank · 振幅秩 | `amplitudes_rank_eq` | [LaughlinE03Physical.lean#L18](FQHEResearch/LaughlinE03Physical.lean#L18) |
| Density rank · 密度矩阵秩 | `density_rank_eq` | [LaughlinE03Physical.lean#L24](FQHEResearch/LaughlinE03Physical.lean#L24) |
| Singular count · 奇异值计数 | `singular_count_eq` | [LaughlinE03Physical.lean#L30](FQHEResearch/LaughlinE03Physical.lean#L30) |
| Total singular count · 奇异值总数 | `total_singular_count` | [LaughlinE03Physical.lean#L37](FQHEResearch/LaughlinE03Physical.lean#L37) |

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

## E05

**Minimum interaction order for the orbital support · 选出轨道纠缠支撑的最低相互作用体数**

[Lean · E05](FQHEResearch/Results/E05.lean) · [Paper X](../papers/08-laughlin-oes.en.md#oddorder) · [第十篇](../papers/08-laughlin-oes.md#oddorder)

A single collection of local matrices acts in all particle sectors, with positive semidefiniteness imposed on the total number-conserving Hamiltonian. Write q = ⌈ℓ/r⌉ and δ = ℓ−1−r(q−1). The least order is r for q ≥ r and q + 𝟙[δ ≥ q] otherwise. At ℓ ≥ r(r−1) the quotient by all lower-order consequences has dimension ℓ−r(r−1)+1. For m = 5 and ℓ ≥ 6 the explicit pair and triple squares, including the boundary pair combination, select the density-matrix support.

各粒子数扇区共用一组局域矩阵，要求守粒子数的总哈密顿量正半定。记 q = ⌈ℓ/r⌉、δ = ℓ−1−r(q−1)。当 q ≥ r 时最低体数为 r，否则为 q + 𝟙[δ ≥ q]。在 ℓ ≥ r(r−1) 时，模去低体条件的全部推论，独立新条件有 ℓ−r(r−1)+1 个。m = 5 且 ℓ ≥ 6 时，含边界二体组合的显式二体与三体平方和选出密度矩阵的支撑。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Least interaction order · 最低体数 | `minimum_interaction_order` | [LaughlinE05Physical.lean#L32](FQHEResearch/LaughlinE05Physical.lean#L32) |
| Order at large cuts · 大切口的体数 | `minimum_large` | [LaughlinE05Physical.lean#L48](FQHEResearch/LaughlinE05Physical.lean#L48) |
| New independent conditions · 独立新条件数 | `new_conditions_count` | [LaughlinE05Final.lean#L11](FQHEResearch/LaughlinE05Final.lean#L11) |
| Quotient by old conditions · 商去旧条件 | `new_conditions_quotient` | [LaughlinE05Annihilators.lean#L38](FQHEResearch/LaughlinE05Annihilators.lean#L38) |
| Annihilator of lower-order consequences · 低体推论的零化子 | `consequences_annihilator` | [LaughlinE05Annihilators.lean#L9](FQHEResearch/LaughlinE05Annihilators.lean#L9) |
| Relation space and annihilator · 关系空间与零化子 | `relations_annihilator` | [LaughlinE05Annihilators.lean#L26](FQHEResearch/LaughlinE05Annihilators.lean#L26) |
| Density-matrix support · 密度矩阵支撑 | `density_support` | [LaughlinE05Density.lean#L45](FQHEResearch/LaughlinE05Density.lean#L45) |
| Positive Hamiltonian at 1/5 · 五分之一填充的正半定哈密顿量 | `fifth_physical` | [LaughlinE05Final.lean#L21](FQHEResearch/LaughlinE05Final.lean#L21) |
| Kernel in density coordinates · 密度矩阵坐标下的核 | `fifth_density` | [LaughlinE05Final.lean#L32](FQHEResearch/LaughlinE05Final.lean#L32) |
| Minimality at 1/5 · 五分之一填充的最小性 | `fifth_minimal` | [LaughlinE05Final.lean#L39](FQHEResearch/LaughlinE05Final.lean#L39) |
| All sectors of the explicit model · 显式模型的各粒子数扇区 | `fifth_realizes` | [LaughlinE05FifthKernel.lean#L60](FQHEResearch/LaughlinE05FifthKernel.lean#L60) |
| Local terms · 局域项 | `fifth_local` | [LaughlinE05Fifth.lean#L29](FQHEResearch/LaughlinE05Fifth.lean#L29) |
| Pair quadratic form · 二体二次型 | `fifth_pair_diag` | [LaughlinE05Formula.lean#L24](FQHEResearch/LaughlinE05Formula.lean#L24) |
| Triple quadratic form · 三体二次型 | `fifth_triple_diag` | [LaughlinE05Formula.lean#L33](FQHEResearch/LaughlinE05Formula.lean#L33) |
| Weighted pair annihilator · 带权二体湮灭算符 | `pairOp_physical` | [LaughlinE05SlaterFormula.lean#L10](FQHEResearch/LaughlinE05SlaterFormula.lean#L10) |
| Weighted triple annihilator · 带权三体湮灭算符 | `tripleOp_physical` | [LaughlinE05SlaterFormula.lean#L28](FQHEResearch/LaughlinE05SlaterFormula.lean#L28) |
| Ordered orbital triples · 有序三轨道 | `tripleOp_ordered` | [LaughlinE05OrderedTriple.lean#L61](FQHEResearch/LaughlinE05OrderedTriple.lean#L61) |
| Independence modulo pair consequences · 模去二体推论后的独立性 | `tripleOp_independent` | [LaughlinE05TripleRank.lean#L28](FQHEResearch/LaughlinE05TripleRank.lean#L28) |
| Triple operators in the quotient · 三体算符的商类 | `tripleClass_eq` | [LaughlinE05TripleRank.lean#L17](FQHEResearch/LaughlinE05TripleRank.lean#L17) |
| Complete pair test · 完整二体检验 | `pairPass_iff` | [LaughlinE05PairKernel.lean#L26](FQHEResearch/LaughlinE05PairKernel.lean#L26) |
| Complete triple test · 完整三体检验 | `triplePass_iff` | [LaughlinE05TripleKernel.lean#L10](FQHEResearch/LaughlinE05TripleKernel.lean#L10) |

## F05

**Body order required to select orbital Schmidt supports · 选出轨道 Schmidt 支撑所需的体数**

[Lean · F05](FQHEResearch/Results/F05.lean) · [Paper V](../papers/05-edge.en.md#window) · [第五篇](../papers/05-edge.md#window)

Fix even p ≥ 2 and the first ℓ polar orbitals. The [support](FQHEResearch/ChargedF05Support.lean#L21) is the span of conditional columns of the fully projected Jain state with all complementary orbitals outside the window. Its basis can be rescaled by nonzero orbital factors. The [selection condition](FQHEResearch/ChargedF05Layers.lean#L23) imposes one number-conserving interaction with that kernel in every sector from 0 to ℓ, allowing signed terms.

取正偶数 p，固定极区前 ℓ 个轨道。对完全投影 Jain 态，把其余粒子固定到窗外轨道，所得系数列张成 Schmidt 支撑。各轨道允许非零重标度。要求同一个守粒子数相互作用在 0 至 ℓ 的每个扇区均以相应支撑为核，允许正负抵消。

For each ℓ take a shell parameter at least [`shellSize p ℓ`](FQHEResearch/ChargedF05Size.lean#L39). The [Schmidt sectors then stabilize](FQHEResearch/ChargedF05Stabilize.lean#L40). For 3 ≤ a ≤ ℓ the [threshold in (W.1)](FQHEResearch/ChargedF05Degrees.lean#L17) gives b<sub>ℓ</sub> ≥ a whenever ℓ ≥ L<sub>p,a</sub>. Every eventually valid order sequence, including the minima, obeys liminf b<sub>ℓ</sub>/√ℓ ≥ 2 as ℓ → ∞. The shell threshold depends on ℓ.

对每个 ℓ，先把闭壳层参数取到 `shellSize p ℓ` 以上，此时各扇区的 Schmidt 支撑已经稳定。取 3 ≤ a ≤ ℓ，若 ℓ ≥ L<sub>p,a</sub>，式 (W.1) 给出 b<sub>ℓ</sub> ≥ a。任何从某个窗宽起满足选态条件的体数序列在 ℓ → ∞ 时均满足 liminf b<sub>ℓ</sub>/√ℓ ≥ 2，最小体数也满足这一界。球面尺寸阈值依赖于 ℓ。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Witness outside the next Schmidt support · 下一粒子数扇区的支撑外见证态 | `all_witness` | [ChargedF05OriginalWindow.lean#L15](FQHEResearch/ChargedF05OriginalWindow.lean#L15) |
| Lower bound on a common interaction order · 共同作用的体数下界 | `all_window_orders` | [ChargedF05OriginalWindow.lean#L29](FQHEResearch/ChargedF05OriginalWindow.lean#L29) |
| Lower limit after division by √ℓ · 除以 √ℓ 后的下极限 | `original_window_liminf` | [ChargedF05OriginalWindow.lean#L42](FQHEResearch/ChargedF05OriginalWindow.lean#L42) |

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

## H03

**Regular and paired branches on the disk · 圆盘普通分支与配对分支**

[Lean · H03](FQHEResearch/Results/H03.lean) · [Paper V](../papers/05-edge.en.md#diskbound) · [第五篇](../papers/05-edge.md#diskbound)

No orbital cutoff is imposed. For even p ≥ 2 and complex t ≠ 0, use m = N+1 electrons. The statement covers all integer offsets 0 ≤ j ≤ R if m > 4R+2+5⌊1+√(1+4R)⌋. Setting R = j gives the bound in the paper. The kernels for the individual local tests and their grouped version coincide.

圆盘不设轨道截断。取正偶数 p、有限非零复数 t，Lean 中电子数为 m = N+1。当 m > 4R+2+5⌊1+√(1+4R)⌋ 时，结论同时覆盖所有整数偏移 0 ≤ j ≤ R。取 R = j 即得原文阈值。逐项检验的局域算符与合并约束的算符具有相同的核。

In (V.3) [`count false`](FQHEResearch/PairedH03Lattice.lean#L30) sums the two-partition coefficients with twice the neutral charge d satisfying d+m ≡ 0 (mod 2). Only at t = 2/3 is `count true` added, with [d+m ≡ 0 (mod 4)](FQHEResearch/PairedH03Lattice.lean#L10). For even m the total at this coupling is 3/2 of the regular count.

式 (V.3) 的 `count false` 对中性荷的两倍 d 求和，取 d+m 为偶数的双分拆系数。仅在 t = 2/3 时另加 `count true`，其条件为 d+m 被 4 整除。偶数 m 在该点的总计数为普通计数的 3/2。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Disk count after removing the Jastrow factor · 提出 Jastrow 因子后的圆盘计数 | `disk_exact` | [PairedH03OriginalLocal.lean#L17](FQHEResearch/PairedH03OriginalLocal.lean#L17) |
| Count in the electron sector · 电子扇区计数 | `electron_exact` | [PairedH03OriginalLocal.lean#L42](FQHEResearch/PairedH03OriginalLocal.lean#L42) |
| Critical count at even particle number · 偶数粒子临界计数 | `even_electron_exact` | [PairedH03OriginalLocal.lean#L48](FQHEResearch/PairedH03OriginalLocal.lean#L48) |
| Degree, antisymmetry and full disk count · 次数、反对称性与完整圆盘计数 | `original_local_disk_count` | [PairedH03OriginalLocal.lean#L58](FQHEResearch/PairedH03OriginalLocal.lean#L58) |
| Canonical choice of two pairs · 两对粒子的标准选取 | `canonicalPairs_spec` | [PairedH03CanonicalTaylor.lean#L18](FQHEResearch/PairedH03CanonicalTaylor.lean#L18) |
| Contact test in the chosen ordering · 标准次序下的接触检验 | `canonical_contact_iff` | [PairedH03CanonicalTaylor.lean#L21](FQHEResearch/PairedH03CanonicalTaylor.lean#L21) |
| Restriction to the diagonal is idempotent · 对角限制的幂等性 | `diagonal_idem` | [PairedH03CanonicalTaylor.lean#L49](FQHEResearch/PairedH03CanonicalTaylor.lean#L49) |
| Remainder after diagonal restriction · 对角限制的余项 | `diagonal_remainder` | [PairedH03CanonicalTaylor.lean#L59](FQHEResearch/PairedH03CanonicalTaylor.lean#L59) |
| Order of the three channels · 三个通道的消失阶数 | `channels_order` | [PairedH03CanonicalTaylor.lean#L81](FQHEResearch/PairedH03CanonicalTaylor.lean#L81) |
| Remainder of the restricted Taylor term · 限制后泰勒项的余项 | `jet_diagonal_remainder` | [PairedH03CanonicalTaylor.lean#L128](FQHEResearch/PairedH03CanonicalTaylor.lean#L128) |
| Equivalent Taylor contact condition · 等价的泰勒接触条件 | `contact_taylor_iff` | [PairedH03CanonicalTaylor.lean#L148](FQHEResearch/PairedH03CanonicalTaylor.lean#L148) |
| Kernel of one penalty · 单个惩罚项的核 | `passPenalty_zero` | [PairedH03DiskPositive.lean#L22](FQHEResearch/PairedH03DiskPositive.lean#L22) |
| Expectation of one penalty · 单个惩罚项的期望值 | `passPenalty_expectation` | [PairedH03DiskPositive.lean#L28](FQHEResearch/PairedH03DiskPositive.lean#L28) |
| Positive sum of projectors · 投影之和的正性 | `projectorSum_expectation` | [PairedH03DiskPositive.lean#L47](FQHEResearch/PairedH03DiskPositive.lean#L47) |
| Common kernel of the projector sum · 投影之和的公共核 | `projectorSum_zero` | [PairedH03DiskPositive.lean#L53](FQHEResearch/PairedH03DiskPositive.lean#L53) |
| One grouped constraint in electron coordinates · 电子坐标中的一个分组约束 | `physicalPass_mem` | [PairedH03DiskPositive.lean#L130](FQHEResearch/PairedH03DiskPositive.lean#L130) |
| All grouped constraints · 全部分组约束 | `pass_all_iff` | [PairedH03DiskPositive.lean#L144](FQHEResearch/PairedH03DiskPositive.lean#L144) |
| Kernel of the grouped disk operator · 分组圆盘算符的核 | `diskHamiltonian_zero` | [PairedH03DiskPositive.lean#L175](FQHEResearch/PairedH03DiskPositive.lean#L175) |
| Kernel dimension in electron coordinates · 电子坐标下的核维数 | `diskHamiltonian_finrank` | [PairedH03DiskPositive.lean#L181](FQHEResearch/PairedH03DiskPositive.lean#L181) |
| Count for the grouped Hamiltonian · 分组哈密顿量的计数 | `diskHamiltonian_count` | [PairedH03DiskPositive.lean#L197](FQHEResearch/PairedH03DiskPositive.lean#L197) |
| Local tests on the quotient polynomial · 商多项式的局域检验 | `localQPart_all_iff` | [PairedH03IndividualLocal.lean#L44](FQHEResearch/PairedH03IndividualLocal.lean#L44) |
| One local constraint on electrons · 电子的单项局域约束 | `localPhysicalPass_mem` | [PairedH03IndividualLocal.lean#L86](FQHEResearch/PairedH03IndividualLocal.lean#L86) |
| Intersection of all local constraints · 所有局域约束的交 | `local_pass_all_iff` | [PairedH03IndividualLocal.lean#L100](FQHEResearch/PairedH03IndividualLocal.lean#L100) |
| Sum of local squared norms · 局域范数平方之和 | `localDiskHamiltonian_expectation` | [PairedH03IndividualLocal.lean#L125](FQHEResearch/PairedH03IndividualLocal.lean#L125) |
| Kernel for the individual local tests · 逐项局域检验的核 | `localDiskHamiltonian_zero` | [PairedH03IndividualLocal.lean#L131](FQHEResearch/PairedH03IndividualLocal.lean#L131) |
| Equality with the grouped kernel · 与分组约束等核 | `local_grouped_kernel_eq` | [PairedH03IndividualLocal.lean#L139](FQHEResearch/PairedH03IndividualLocal.lean#L139) |
| Low-sector count for local tests · 局域约束的低阶计数 | `localDiskHamiltonian_count` | [PairedH03IndividualLocal.lean#L145](FQHEResearch/PairedH03IndividualLocal.lean#L145) |
| Even-sector count at the critical coupling · 临界耦合下偶数粒子的计数 | `localDiskHamiltonian_even_count` | [PairedH03IndividualLocal.lean#L153](FQHEResearch/PairedH03IndividualLocal.lean#L153) |

## H04

**Four- and seven-body selection · 四体和七体接触选支**

[Lean · H04](FQHEResearch/Results/H04.lean) · [Paper VIII](../papers/06-pairing.en.md#seven) · [第八篇](../papers/06-pairing.md#seven)

At spherical coexistence the four-body contact annihilates the paired branch and excludes the regular branch. The seven-body contact annihilates the regular branch and excludes the paired branch. Each positive addition selects its indicated line in the physical statistics sector. The seven-body term vanishes on the original kernel at finite t ≠ 2/3.

球面共存时，四体接触湮灭配对支并排除普通支，七体接触湮灭普通支并排除配对支。各正项在物理交换统计扇区内选出相应直线。有限 t ≠ 2/3 时，七体项在原核上自动消失。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Four-body selected kernel · 四体选支核 | `kernelA` | [PairedH04Selection.lean#L21](FQHEResearch/PairedH04Selection.lean#L21) |
| Seven-body selected kernel · 七体选支核 | `kernelB` | [PairedH04Selection.lean#L25](FQHEResearch/PairedH04Selection.lean#L25) |
| Paired selection · 配对支选取 | `select_paired` | [PairedH04Selection.lean#L35](FQHEResearch/PairedH04Selection.lean#L35) |
| Empty four-body kernel · 四体无零模 | `select_empty` | [PairedH04Selection.lean#L47](FQHEResearch/PairedH04Selection.lean#L47) |
| Regular selection · 普通支选取 | `select_regular` | [PairedH04Selection.lean#L60](FQHEResearch/PairedH04Selection.lean#L60) |
| Coexistence selection · 共存核选支 | `coexistence_selection` | [PairedH04Selection.lean#L74](FQHEResearch/PairedH04Selection.lean#L74) |
| Four-body paired zero · 配对态四体零响应 | `A_paired` | [PairedH04Responses.lean#L31](FQHEResearch/PairedH04Responses.lean#L31) |
| Four-body regular signal · 普通态四体非零响应 | `A_regular` | [PairedH04Responses.lean#L38](FQHEResearch/PairedH04Responses.lean#L38) |
| Seven-body regular zero · 普通态七体零响应 | `B_regular` | [PairedH04Responses.lean#L45](FQHEResearch/PairedH04Responses.lean#L45) |
| Seven-body paired signal · 配对态七体非零响应 | `B_paired` | [PairedH04Responses.lean#L51](FQHEResearch/PairedH04Responses.lean#L51) |
| Automatic seven-body zero · 七体自动消失 | `B_automatic` | [PairedH04Responses.lean#L59](FQHEResearch/PairedH04Responses.lean#L59) |
| Four-body degree · 四体次数 | `four_degree` | [PairedH04Four.lean#L44](FQHEResearch/PairedH04Four.lean#L44) |
| Seven-body degree · 七体次数 | `seven_degree` | [PairedH04SevenLabels.lean#L29](FQHEResearch/PairedH04SevenLabels.lean#L29) |
| Double-pair evaluation · 双对读数 | `four_quotient` | [PairedH04Evaluation.lean#L98](FQHEResearch/PairedH04Evaluation.lean#L98) |
| Seven-body test identity · 七体检验恒等式 | `seven_test_eq` | [PairedH04SevenLabels.lean#L65](FQHEResearch/PairedH04SevenLabels.lean#L65) |
| Common factor · 公共因子 | `seven_factor` | [PairedH04Seven.lean#L65](FQHEResearch/PairedH04Seven.lean#L65) |
| Seven-body relation · 七体关系 | `three_b_plus_c` | [PairedH04Seven.lean#L54](FQHEResearch/PairedH04Seven.lean#L54) |
| Singlet translation · 单态平移不变性 | `translate_singlet` | [PairedH04Taylor.lean#L41](FQHEResearch/PairedH04Taylor.lean#L41) |
| Center tests · 中心检验 | `pass_iff` | [PairedH04Taylor.lean#L74](FQHEResearch/PairedH04Taylor.lean#L74) |
| Contact kernel equivalence · 接触核等价 | `contact_iff` | [PairedH04Penalty.lean#L85](FQHEResearch/PairedH04Penalty.lean#L85) |
| Strictly positive response · 严格正响应 | `contact_positive` | [PairedH04Penalty.lean#L74](FQHEResearch/PairedH04Penalty.lean#L74) |
| Contact expectation · 接触期望值 | `contact_expectation` | [PairedH04Penalty.lean#L54](FQHEResearch/PairedH04Penalty.lean#L54) |
| Seven-label Vandermonde divisor · 七标号 Vandermonde 因子 | `seven_dvd` | [PairedH04Edges.lean#L67](FQHEResearch/PairedH04Edges.lean#L67) |

## JK01

**Physical projection and the JK and HC endpoints · 物理投影及 JK、HC 两端点**

[Lean · JK01](FQHEResearch/Results/JK01.lean) · [Paper XI](../papers/jk-two.en.md#microscopic) · [第十一篇](../papers/jk-two.md#microscopic) · [Proof](../papers/jk-two.en.md#projectionproof) · [证明](../papers/jk-two.md#projectionproof)

On the sphere let N = 2n ≥ 6, p = 2r ≥ 2 and let Δ denote the Vandermonde factor. Write P<sub>q</sub> for the full LLL projection of Φ₂Δ<sup>q</sup> at flux q(N−1)+n−2. The physical normalization uses C<sub>q</sub> = q(N−1)+n. Lean uses n = k+3. For a positive paper exponent q, the [parameter index](FQHEResearch/JainCuspNormal.lean#L36) is q−1, while [`nativePhysicalProjection`](FQHEResearch/JainJK01Samples.lean#L16) takes q itself.

在球面取 N = 2n ≥ 6、p = 2r ≥ 2。记 Δ 为范德蒙德因子，P<sub>q</sub> 为 Φ₂Δ<sup>q</sup> 在磁通 q(N−1)+n−2 下的完全 LLL 投影，取 C<sub>q</sub> = q(N−1)+n。Lean 中 n = k+3。原文的正整数 q 在 `physicalParameter` 中用 q−1 索引，在 `nativePhysicalProjection` 中直接用 q。

The cross-multiplied identity is Δ<sup>q−1</sup> Ψ(3+1/q) = (C<sub>q</sub>/q)<sup>n+1</sup> Δ<sup>p−1</sup> P<sub>q</sub>. Polynomial cancellation gives exact division for q > p. The samples q = p and q = 1 give full projection and one-factor HC. The limit q → ∞ at fixed N is the JK column state with the scalar in `literal_JK_endpoint`. HC has nonzero pair weight at relative M = p−1.

交叉相乘得到 Δ<sup>q−1</sup> Ψ(3+1/q) = (C<sub>q</sub>/q)<sup>n+1</sup> Δ<sup>p−1</sup> P<sub>q</sub>。在多项式环中约分即得 q > p 时的整除性。q = p 为完全投影，q = 1 为单幂 HC。固定 N 令 q 趋于无穷，得到逐列 JK 态，整体因子见 `literal_JK_endpoint`。HC 在二体相对角动量 M = p−1 通道的权重严格非零。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Coefficients of the physical LLL projection · 物理 LLL 投影系数 | `native_physical_coeff` | [JainJK01Samples.lean#L20](FQHEResearch/JainJK01Samples.lean#L20) |
| Cross-multiplied identity for the projected samples · 投影样本的交叉相乘恒等式 | `native_sample_cross` | [JainJK01Samples.lean#L44](FQHEResearch/JainJK01Samples.lean#L44) |
| Normalization of the JK column determinant · JK 逐列行列式的归一化 | `literal_JK_endpoint` | [JainJK01Original.lean#L19](FQHEResearch/JainJK01Original.lean#L19) |
| JK limit at fixed particle number · 固定粒子数的 JK 极限 | `JK_native_limit` | [JainJK01Original.lean#L69](FQHEResearch/JainJK01Original.lean#L69) |
| Nonzero pair weight in the HC state · HC 态非零的二体通道权重 | `HC_pair_weight` | [JainJK01Original.lean#L75](FQHEResearch/JainJK01Original.lean#L75) |

## JK02

**One six-particle multiplet selects a unique densest state · 一个六体多重态选出唯一最密态**

[Lean · JK02](FQHEResearch/Results/JK02.lean) · [Paper XI](../papers/jk-two.en.md#parent) · [第十一篇](../papers/jk-two.md#parent) · [Proof](../papers/jk-two.en.md#parentproof) · [证明](../papers/jk-two.md#parentproof)

Use the [JK01](#jk01) shells at flux N<sub>φ</sub> = p(N−1)+n−2. The two- through five-particle penalties are positive in every prohibited channel. Their common kernel consists of ⌊(n+1)/2⌋ singlets. With n = k+3 this count is natural-number division `(k+4)/2`. For each real 3 ≤ t ≤ 4 the [Hamiltonian](FQHEResearch/JainJK02LiteralHamiltonian.lean#L12) adds one positive six-body penalty at relative M = 15p+3. The Riesz representative in the spherical metric is projected onto the physical highest weights. The penalty includes all normalized magnetic descendants.

沿用 [JK01](#jk01) 的闭壳条件，电子磁通为 N<sub>φ</sub> = p(N−1)+n−2。二至五体所有受罚通道的权重均为正，公共核含 ⌊(n+1)/2⌋ 个单态。令 n = k+3，Lean 中该维数写成自然数除法 `(k+4)/2`。对每个实参数 3 ≤ t ≤ 4，在六体相对角动量 M = 15p+3 处加入一项正惩罚。其方向由球面内积的 Riesz 代表元向物理最高权子空间投影得到，惩罚覆盖归一化后的全部磁量子数分量。

The selected state is nonzero, spans the kernel and has no zero-mode competitor at smaller flux. The separate four-particle check reuses `nativeFour_ne`, `nativeFour_mem`, `originalH_four_lower_flux` in [A01](#a01) and `four_physical_singlet` in [A02](#a02).

所选态非零并张成整个核，更低磁通无零模。另列的四粒子边界共用 [A01](#a01) 的 `nativeFour_ne`、`nativeFour_mem`、`originalH_four_lower_flux` 和 [A02](#a02) 的 `four_physical_singlet`。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Physical polynomial on the curve · 曲线上的物理多项式 | `physicalCurve_val` | [JainJK02Original.lean#L22](FQHEResearch/JainJK02Original.lean#L22) |
| Nonzero physical state · 物理态非零 | `physicalCurve_ne` | [JainJK02Original.lean#L25](FQHEResearch/JainJK02Original.lean#L25) |
| Dimension before six-body selection · 加入六体选择前的核维数 | `lowerKernel_dim` | [JainJK02Original.lean#L36](FQHEResearch/JainJK02Original.lean#L36) |
| Criterion for the lower-body kernel · 低体数公共核判据 | `lowerKernel_iff` | [JainJK02Original.lean#L43](FQHEResearch/JainJK02Original.lean#L43) |
| Every vector in the lower kernel is a singlet · 低体数公共核全为单态 | `lowerKernel_singlet` | [JainJK02Original.lean#L59](FQHEResearch/JainJK02Original.lean#L59) |
| The prescribed point is a zero mode · 指定参数点给出零模 | `physicalCurve_selected` | [JainJK02Original.lean#L67](FQHEResearch/JainJK02Original.lean#L67) |
| Exclusion at lower flux · 更低磁通无零模 | `literalH_lower_flux` | [JainJK02Original.lean#L78](FQHEResearch/JainJK02Original.lean#L78) |
| Expectation as a sum of local penalties · 局域惩罚项之和的期望值 | `literalH_expectation` | [JainJK02LiteralHamiltonian.lean#L16](FQHEResearch/JainJK02LiteralHamiltonian.lean#L16) |
| Six-particle test on one subset · 指定六粒子组的检验 | `subsetAt_zero_iff` | [JainJK02LiteralHamiltonian.lean#L28](FQHEResearch/JainJK02LiteralHamiltonian.lean#L28) |
| Relation between the two Hamiltonian kernels · 两种哈密顿量定义的核对应 | `literalH_kernel_eq` | [JainJK02LiteralHamiltonian.lean#L36](FQHEResearch/JainJK02LiteralHamiltonian.lean#L36) |
| Uniqueness of the chosen ray · 指定射线的唯一性 | `literalH_curve_line` | [JainJK02LiteralHamiltonian.lean#L76](FQHEResearch/JainJK02LiteralHamiltonian.lean#L76) |
| Evaluation of the polynomial family · 多项式族的求值 | `curveState_value` | [JainJK02Curve.lean#L30](FQHEResearch/JainJK02Curve.lean#L30) |
| Values at the integer samples · 正整数样本处的取值 | `curveState_sample` | [JainJK02Curve.lean#L38](FQHEResearch/JainJK02Curve.lean#L38) |
| Span of the real segment · 实参数线段张成的空间 | `arcSpan_eq_W` | [JainJK02Curve.lean#L66](FQHEResearch/JainJK02Curve.lean#L66) |
| Nonvanishing along the curve · 曲线各点非零 | `curve_nonzero_all` | [JainJK02Distinct.lean#L26](FQHEResearch/JainJK02Distinct.lean#L26) |
| Distinct parameters give distinct rays · 不同参数对应不同射线 | `curve_ray_injective` | [JainJK02Distinct.lean#L40](FQHEResearch/JainJK02Distinct.lean#L40) |
| Riesz representative in the spherical metric · 球面内积下的 Riesz 代表元 | `rawLocalRieszAt_inner` | [JainJK02RieszAt.lean#L35](FQHEResearch/JainJK02RieszAt.lean#L35) |
| Projection to the physical highest weights · 投影至物理最高权子空间 | `localDirectionAt_mem` | [JainJK02RieszAt.lean#L51](FQHEResearch/JainJK02RieszAt.lean#L51) |
| Action of the projected representative · 投影后代表元的作用 | `localDirectionAt_inner` | [JainJK02RieszAt.lean#L57](FQHEResearch/JainJK02RieszAt.lean#L57) |
| Total spin of the multiplet · 多重态的总角动量 | `directionAt_spin` | [JainJK02NormalizedMultiplet.lean#L13](FQHEResearch/JainJK02NormalizedMultiplet.lean#L13) |
| Kernel of the multiplet projector · 多重态投影的核 | `directionAt_projector_zero` | [JainJK02NormalizedMultiplet.lean#L20](FQHEResearch/JainJK02NormalizedMultiplet.lean#L20) |
| Normalized magnetic descendants · 归一化磁量子数分量 | `normalizedDesc_literal` | [JainJK02NormalizedMultiplet.lean#L32](FQHEResearch/JainJK02NormalizedMultiplet.lean#L32) |
| One rank-one term · 单个秩一项 | `normalizedDesc_rank_one` | [JainJK02NormalizedMultiplet.lean#L42](FQHEResearch/JainJK02NormalizedMultiplet.lean#L42) |
| Full multiplet projector · 完整多重态投影 | `normalizedDesc_sum` | [JainJK02NormalizedMultiplet.lean#L75](FQHEResearch/JainJK02NormalizedMultiplet.lean#L75) |
| Matching formula for the curve · 曲线的配对求和公式 | `curve_matching` | [JainJK02MatchingInterpolation.lean#L51](FQHEResearch/JainJK02MatchingInterpolation.lean#L51) |
| Unique regular extension of the matching formula · 配对式的唯一正则延拓 | `literal_matching_regular_unique` | [JainJK02MatchingRegular.lean#L48](FQHEResearch/JainJK02MatchingRegular.lean#L48) |
| Matching sum at the discrete samples · 离散投影样本的配对和 | `curve_sample_matching` | [JainJK02NativeMatchingSample.lean#L63](FQHEResearch/JainJK02NativeMatchingSample.lean#L63) |
| Four particles have no six-body penalty · 四粒子情形没有六体惩罚 | `literalH_four_eq_lower` | [JainJK02FourBoundary.lean#L11](FQHEResearch/JainJK02FourBoundary.lean#L11) |
| Kernel at four particles · 四粒子的核 | `literalH_four_line` | [JainJK02FourBoundary.lean#L22](FQHEResearch/JainJK02FourBoundary.lean#L22) |
| Four-particle kernel as a line · 四粒子核为一维 | `four_eq_line` | [JainA02FourCompletion.lean#L32](FQHEResearch/JainA02FourCompletion.lean#L32) |
| Lower-flux obstruction from the lower terms · 低体数项对更低磁通的限制 | `original_lower_flux_no_zero` | [JainA01LowerFlux.lean#L98](FQHEResearch/JainA01LowerFlux.lean#L98) |
| Zero direction forces a trivial test · 方向为零时检验恒为零 | `directionalQAt_zero_direction` | [JainJK02DirectionNonzero.lean#L10](FQHEResearch/JainJK02DirectionNonzero.lean#L10) |
| Nonzero penalized direction on the real segment · 实参数线段上受罚方向非零 | `localDirectionAt_ne` | [JainJK02DirectionNonzero.lean#L26](FQHEResearch/JainJK02DirectionNonzero.lean#L26) |
| Four-particle determinant · 四粒子行列式 | `four_det_raw` | [JainJK02FourSample.lean#L14](FQHEResearch/JainJK02FourSample.lean#L14) |
| Nonzero four-particle scale · 四粒子比例因子非零 | `fourScale_ne` | [JainJK02FourSample.lean#L32](FQHEResearch/JainJK02FourSample.lean#L32) |
| Rescaled four-particle determinant · 四粒子行列式的重标度 | `four_det_scaled` | [JainJK02FourSample.lean#L37](FQHEResearch/JainJK02FourSample.lean#L37) |
| Four-particle sample on the matching line · 四粒子配对射线上的样本 | `four_matching_sample` | [JainJK02FourSample.lean#L47](FQHEResearch/JainJK02FourSample.lean#L47) |
| Nonzero evaluation at distinct points · 互异点处的非零取值 | `four_eval_witness` | [JainJK02FourInterpolation.lean#L13](FQHEResearch/JainJK02FourInterpolation.lean#L13) |
| Four-particle interpolation identity · 四粒子插值恒等式 | `four_matching_cross` | [JainJK02FourInterpolation.lean#L28](FQHEResearch/JainJK02FourInterpolation.lean#L28) |
| Matching sum on the four-particle line · 四粒子射线上的配对和 | `four_matching_line` | [JainJK02FourInterpolation.lean#L54](FQHEResearch/JainJK02FourInterpolation.lean#L54) |
| Empty matching at the endpoint · 端点仅保留空配对 | `matching_empty_only` | [JainJK02FourEndpoint.lean#L12](FQHEResearch/JainJK02FourEndpoint.lean#L12) |
| Distinct coordinates for the four-particle test · 四粒子检验坐标互异 | `z4_injective` | [JainJK02FourEndpoint.lean#L26](FQHEResearch/JainJK02FourEndpoint.lean#L26) |
| Logarithmic derivatives at the test points · 检验点的对数导数 | `field4` | [JainJK02FourEndpoint.lean#L32](FQHEResearch/JainJK02FourEndpoint.lean#L32) |
| Evaluation of the matching matrix · 配对矩阵的求值 | `matchingMatrix_z4` | [JainJK02FourEndpoint.lean#L45](FQHEResearch/JainJK02FourEndpoint.lean#L45) |
| Determinant of the evaluated matrix · 数值代入后的行列式 | `numericMatrix_det` | [JainJK02FourEndpoint.lean#L55](FQHEResearch/JainJK02FourEndpoint.lean#L55) |
| Nonzero four-particle JK endpoint · 四粒子 JK 端点非零 | `four_endpoint_nonzero` | [JainJK02FourEndpoint.lean#L78](FQHEResearch/JainJK02FourEndpoint.lean#L78) |
| Four-particle endpoint on the same ray · 四粒子端点属于同一射线 | `four_matching_endpoint` | [JainJK02FourEndpoint.lean#L92](FQHEResearch/JainJK02FourEndpoint.lean#L92) |

## JK04

**Minimum uniform rank preserving every kernel · 保持全部核的最小统一秩上限**

[Lean · JK04](FQHEResearch/Results/JK04.lean) · [Paper XI](../papers/jk-two.en.md#reduction) · [第十一篇](../papers/jk-two.md#reduction) · [Proof](../papers/jk-two.en.md#reductionproof) · [证明](../papers/jk-two.md#reductionproof)

Fix 3 ≤ t ≤ 4 and p = 2r ≥ 2. At each flux use one rotationally invariant [list](FQHEResearch/JainJK04SignedTotal.lean#L9) across particle numbers after subtracting the scalar. Signed coefficients are allowed. The cost is the sum of [multiplicity-block ranks](FQHEResearch/JainJK04SignedRank.lean#L40), counted on highest weights. The reduced list preserves the [JK02](#jk02) kernel everywhere with cost at most r+3. Testing N = 2,…,6 at flux 5p+1 already forces that lower bound on any uniform cap.

固定 3 ≤ t ≤ 4、p = 2r ≥ 2。扣除常数项后，每个磁通下各粒子数共用一份旋转标量清单，允许正负系数。代价是各最高权重数块的秩之和。精简清单在所有磁通和粒子数下保留 [JK02](#jk02) 的核，代价至多 r+3。仅在磁通 5p+1 检验 N = 2,…,6，就迫使统一上限至少为 r+3。

In the Lean labels, n counts particles minus one and the argument M of `LocalFamily` is the magnetic flux. For 2/5 the physical labels (body order, relative M) are (3,3), (4,10), (5,20) and (6,33), with one direction per block. Equality of kernels leaves positive energies unspecified.

Lean 中局域算符的下标 n 对应 n+1 个粒子，`LocalFamily` 的参数 M 表示磁通。在 2/5，物理标号（体数，相对角动量 M）为 (3,3)、(4,10)、(5,20)、(6,33)，每块取一个方向。等核条件不固定正能谱。

| Statement · 命题 | Declaration · 声明 | Source · 源码 |
|---|---|---|
| Uniform minimum with signed coefficients · 允许正负系数的统一最小值 | `literal_signed_minimum` | [JainJK04Original.lean#L13](FQHEResearch/JainJK04Original.lean#L13) |
| Four directions at 2/5 · 2/5 的四个方向 | `two_fifths_list` | [JainJK04Original.lean#L26](FQHEResearch/JainJK04Original.lean#L26) |
| Equality of the kernels · 两个模型的核相同 | `reducedAt_equal_kernel` | [JainJK04Reduced.lean#L75](FQHEResearch/JainJK04Reduced.lean#L75) |
| Size of the reduced list · 精简清单的条数 | `reducedAt_count` | [JainJK04Reduced.lean#L22](FQHEResearch/JainJK04Reduced.lean#L22) |
| Constraints imposed by the reduced list · 精简清单施加的约束 | `reducedAt_levels` | [JainJK04Reduced.lean#L44](FQHEResearch/JainJK04Reduced.lean#L44) |
| Constraints imposed by the original list · 原清单施加的约束 | `literalAt_levels` | [JainJK04Reduced.lean#L62](FQHEResearch/JainJK04Reduced.lean#L62) |
| Body order and relative angular momentum · 体数与相对角动量 | `reducedAt_label` | [JainJK04Budget.lean#L7](FQHEResearch/JainJK04Budget.lean#L7) |
| Distinct multiplicity blocks · 互不相同的重数块 | `reducedAt_distinct_labels` | [JainJK04Budget.lean#L13](FQHEResearch/JainJK04Budget.lean#L13) |
| Upper bound on the sum of block ranks · 重数块秩之和的上界 | `reducedAt_rank_budget` | [JainJK04Budget.lean#L24](FQHEResearch/JainJK04Budget.lean#L24) |
| Physical exchange and spin conditions · 物理交换与角动量条件 | `reducedAt_physical` | [JainJK04ReducedPhysical.lean#L20](FQHEResearch/JainJK04ReducedPhysical.lean#L20) |
| One multiplet has highest-weight rank at most one · 单个多重态的最高权秩至多为一 | `multiplet_peak_rank_le` | [JainJK04ReducedRankOnly.lean#L12](FQHEResearch/JainJK04ReducedRankOnly.lean#L12) |
| Lifting a local multiplet projector · 局域多重态投影的提升 | `projector_lift` | [JainJK04MultipletLift.lean#L11](FQHEResearch/JainJK04MultipletLift.lean#L11) |
| Lower bound for a signed list · 带符号清单的秩下界 | `signed_rank_lower` | [JainJK04SignedRank.lean#L93](FQHEResearch/JainJK04SignedRank.lean#L93) |
