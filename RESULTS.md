# Results · 成果索引

[Overview · 总览](README.md) · [Verification · 复算](VERIFICATION.md) · [Review · 审查记录](supplement/REVIEW.md) · [Lean](lean/COVERAGE.md)

94 indexed statements in 12 papers. Each ID follows the result across revisions. Follow a title to the statement. A separate proof link appears when the argument starts in a different section.

12 篇稿件按物理问题组织，共 94 项。编号跟随结论，标题直达原文。若命题与证明分节，另列证明入口。有限体系的计算不能替代一般命题。

## I · Exact local parent Hamiltonians for fully projected two-level Jain states · 完全投影两层 Jain 态的精确局域母哈密顿量

### A01

**[Unique densest zero mode](papers/01-jain.en.md#parent)**

On the sphere with N = 2n ≥ 4 and integer p ≥ 1, the fully projected two-level Jain state is the unique zero mode at flux N<sub>φ</sub> = p(N−1)+n−2. No zero mode exists below N<sub>φ</sub>. Even p gives fermions and odd p gives bosons.

**[唯一最密零模](papers/01-jain.md#parent)**

球面上 N = 2n ≥ 4，p 为正整数。磁通 N<sub>φ</sub> = p(N−1)+n−2 时，完全投影的两层 Jain 态是唯一零模。更低磁通无零模。偶 p 为费米子，奇 p 为玻色子。

[Lean 4 · A01](lean/COVERAGE.md#a01)

### A02

**[Full clustering kernel](papers/01-jain.en.md#clustering)**

At the target flux, the two- through five-body constraints leave exactly floor((N+2)/4) singlets. The projected states at integer q ≥ 1, rescaled by Δ to the power p−q, span this kernel. All higher clustering bounds of the same sequence leave it unchanged.

**[聚类约束的完整核](papers/01-jain.md#clustering)**

在目标磁通，二至五体约束恰好留下 floor((N+2)/4) 个旋转单态。它们由各正整数 q 的投影态乘以 Δ 的 p−q 次幂张成。加入同一系列的全部重合阶下界也不会缩小这个空间。

[Lean 4 · A02](lean/COVERAGE.md#a02)

### A03

**[Rank of the six-body constraint](papers/01-jain.en.md#geometry)**

Let d = floor((N+2)/4). For N ≥ 6 the dual consists of polynomials of degree at most d satisfying 2f′(0)+nf(0) = 0. Six-body measurements span precisely the subspace with f(3+1/p) = 0 and hence have rank d−1.

**[六体条件的秩](papers/01-jain.md#geometry)**

取 d = floor((N+2)/4)。当 N ≥ 6 时，候选空间的对偶由次数至多 d、满足 2f′(0)+nf(0) = 0 的多项式表示。六体测量恰好张满 f(3+1/p) = 0 的子空间，秩为 d−1。

[Lean 4 · A03](lean/COVERAGE.md#a03)

### A04

**[Selected amplitudes](papers/01-jain.en.md#transfer)**

For any p,q ≥ 1 and n ≥ 3, two 2 × 2 matrices give all root-normalized R,S word amplitudes of Eq. (7). The target has q = p. This covers only the specified paired exponents.

**[指定构型的振幅](papers/01-jain.md#transfer)**

任意 p,q ≥ 1、n ≥ 3，式 (7) 的 R、S 串由两个 2 × 2 矩阵给出，目标态取 q = p。仅限指定成对指数，按根系数归一化。

[Lean 4 · A04](lean/COVERAGE.md#a04)

### A05

**[Six-body minimality at fixed cutoff](papers/01-jain.en.md#minimality)**

Fix an integer p ≥ 1 and a relative angular momentum cutoff T. Use the same rotational scalar on all groups of each size. On every sufficiently large closed shell, any rotationally invariant interaction of order at most five having the projected Jain state as an eigenstate gives the same energy to all ⌊(N+2)/4⌋ singlets of A02. The coefficients may have either sign and vary independently with size. With a common cutoff, six bodies suffice to make the target a nondegenerate eigenstate for T ≥ 15p+3. Below that value no body order suffices.

**[固定截断下六体最小性](papers/01-jain.md#minimality)**

固定正整数 p 和相对角动量上限 T。对每个充分大的闭壳层，对相同体数各组施加同一旋转标量。若最高五体的相互作用以投影 Jain 态为本征态，同能空间必包含 A02 的全部 ⌊(N+2)/4⌋ 个单态。允许正负抵消和逐尺寸选取系数。各体数共同截断时，T ≥ 15p+3 时用六体即可使目标态成为非简并本征态。低于该值时任何体数都不够。

[Lean 4 · A05](lean/COVERAGE.md#a05)

### A06

**[Minimum equal-kernel list](papers/01-jain.en.md#reduction)**

At every flux the pair exclusions and one multiplet each at 3p−3, 6p−2, 10p and 15p+3 give the same kernel. Matching all kernels from two through six particles at one N<sub>φ</sub> ≥ 5p+1 requires exactly ⌊(p−1)/2⌋+4 positive multiplet projectors. Section 14 gives separate hypotheses for uniqueness on closed shells alone.

**[等核模型的最少项数](papers/01-jain.md#reduction)**

保留原二体排斥及三至六体在 3p−3、6p−2、10p、15p+3 各一个多重态，任意磁通等核。在同一 N<sub>φ</sub> ≥ 5p+1 同时匹配二至六粒子的核，最少需 ⌊(p−1)/2⌋+4 个正投影多重态。只要求闭壳唯一时，另见第 14 节的条件。

[Lean 4 · A06](lean/COVERAGE.md#a06)

### A07

**[Explicit local contact operators](papers/01-jain.en.md#contact)**

For every integer p ≥ 1, contact derivatives reproduce the reduced operator on the full LLL. Retain the pair terms and use orders 3p−3, 6p−2, 10p, 15p+3. The full and reduced models can have different positive spectra.

**[显式局域接触算符](papers/01-jain.md#contact)**

对每个正整数 p，接触导数在整个最低朗道能级逐项还原精简算符。保留二体项，另用 3p−3、6p−2、10p、15p+3 阶导数。完整模型与精简模型的非零谱可以不同。

[Lean 4 · A07](lean/COVERAGE.md#a07)

### A08

**[Singlets squeezed from the Jain root](papers/01-jain.en.md#squeezing)**

On every closed shell the singlets dominated by the Jain root form exactly the clustering kernel of A02. At p = 2 this proves the 2009 counting conjecture of Regnault, Bernevig and Haldane. Graph polynomials indexed by the maximum number of pairs give an independent proof and an explicit basis.

**[Jain 根构型下的受挤压单态](papers/01-jain.md#squeezing)**

任意闭壳层上，Jain 根支配的旋转单态空间恰等于 A02 的聚类核。取 p = 2 即证 Regnault、Bernevig 与 Haldane 的 2009 年计数猜想。按最多配对数构造的图多项式给出独立证明及一组显式基。

[Lean 4 · A08](lean/COVERAGE.md#a08)

### A09

**[Rotational averaging at fixed total degree](papers/01-jain.en.md#rotation)**

One test collects all coefficients at the chosen degree and can penalize many multiplets. At closure N = 2n, n ≥ 3, the rotational average at six-body degree 15p+3 has the kernel of A01. Use four bodies at degree 6p for n = 2. With h extra flux units, n ≥ 4+5h suffices. At p = 2, n = 3, h = 1 the dimensions are 36 and 28.

**[固定总次数的旋转平均](papers/01-jain.md#rotation)**

固定总次数的检验收集该次数的全部系数，可排斥多个多重态。闭壳 N = 2n、n ≥ 3 时，六体次数 15p+3 的旋转平均与 A01 等核。n = 2 用四体次数 6p。多加 h 个磁通时，n ≥ 4+5h 足够。p = 2、n = 3、h = 1 时两核维数为 36 和 28。

[Lean 4 · A09](lean/COVERAGE.md#a09)

### A10

**[Six-body minimality for growing cutoffs](papers/01-jain.en.md#growing)**

Fix even p ≥ 2 on a sphere with a common interaction on all groups of each size. For rotational scalars of orders two through five with limsup T<sub>N</sub>/N < 1/2 in relative angular momentum, eigenstate status of the projected closed shell forces degeneracy with the full lower-body clustering kernel at large size. Signed size-dependent terms are allowed.

**[增长截断下的六体最小性](papers/01-jain.md#growing)**

球面正偶数 p 固定，同体数各组取相同作用。二至五体旋转标量的相对角动量截断满足 limsup T<sub>N</sub>/N < 1/2 时，即使允许正负项随尺寸变化，只要闭壳投影 Jain 态是本征态，充分大时整个低体聚类核都与它同能。

[Lean 4 · A10](lean/COVERAGE.md#a10)

## II · Three-level Jain parents and their minimum interaction order · 三层 Jain 母哈密顿量与最小体数

### K01

**[Ten-body parent at 3/7](papers/jain-three.en.md#sphere)** · [Proof](papers/jain-three.en.md#projection)

On the sphere at N = 3n and Nφ = 7n−5, B(10,95) has just the projected Jain line for n ≥ 4. Adding B(9,72) covers n ≥ 3. The pole slice has total degree 95.

**[3/7 闭壳的十体母模型](papers/jain-three.md#sphere)** · [证明](papers/jain-three.md#projection)

球面 N = 3n、Nφ = 7n−5。n ≥ 4 时 B(10,95) 的全核为完全投影 Jain 态一条线。加上 B(9,72) 后统一覆盖 n ≥ 3。95 是极点总次数。

[Derivation and certificates · 技术附录](supplement/README.md#k01)

### K02

**[Interaction order and ten-body cutoff at 3/7](papers/jain-three.en.md#minimum)** · [Proof](papers/jain-three.en.md#separation)

For identical rotationally scalar group interactions in the spherical LLL at fixed finite relative cutoff, sufficiently large shells require order ten even with size-dependent Hermitian blocks and cancellations. At order at most ten the ten-body cutoff must reach 95.

**[3/7 的体数和十体截止](papers/jain-three.md#minimum)** · [证明](papers/jain-three.md#separation)

球面 LLL 中每组用同一旋转标量赝势。统一有限相对角动量截止下，充分大闭壳需要十体。允许各重数块为随尺寸变化的厄米矩阵并允许相消。限至十体时十体截止至少 95。

[Derivation and certificates · 技术附录](supplement/README.md#k02)

### K03

**[Six-body parents from p = 3 on](papers/jain-three.en.md#vortices)** · [Proof](papers/jain-three.en.md#orders)

Fix the actual Jastrow exponent p ≥ 3. For N = 3n, n ≥ 3 and Nφ = p(N−1)+n−3, B(6,15p−1) selects the projected state alone. For identical rotationally scalar group terms at uniform finite cutoff, sufficiently large shells require order six and, at that order, cutoff at least 15p−1, allowing cancellations.

**[三层序列从 p = 3 起的六体模型](papers/jain-three.md#vortices)** · [证明](papers/jain-three.md#orders)

固定实际 Jastrow 指数 p ≥ 3。球面 N = 3n、n ≥ 3、Nφ = p(N−1)+n−3，B(6,15p−1) 唯一选出完全投影态。每组用同一旋转标量赝势，截止统一有限时，充分大闭壳需要六体。限至六体时六体截止至少 15p−1，允许相消。

[Derivation and certificates · 技术附录](supplement/README.md#k03)

### K04

**[Densest bosonic zero mode at 3/4](papers/jain-three.en.md#bosons)** · [Proof](papers/jain-three.en.md#bosonproof)

For N = 3n, n ≥ 3, determinant slices of orders nine (0 through 39) and ten (0 through 48) select a unique state at Nφ = 4n−4 with no lower-flux kernel. Necessity of ten and 48 is restricted to that family covering all shells.

**[玻色 3/4 的最密零模](papers/jain-three.md#bosons)** · [证明](papers/jain-three.md#bosonproof)

N = 3n、n ≥ 3。九体 0 至 39、十体 0 至 48 的行列式切片在 Nφ = 4n−4 唯一且更低磁通无核。十体和 48 的必要性限于同时覆盖全部闭壳的指定切片族。

[Derivation and certificates · 技术附录](supplement/README.md#k04)

### K05

**[Sparse multiplet realizations at 3/7](papers/jain-three.en.md#channels)** · [Proof](papers/jain-three.en.md#recovery)

At 3/7, 56 lines suffice for n ≥ 4 and 59 for all n ≥ 3. Preserving the full four- through ten-body contact kernel simultaneously at every particle number for Nφ ≥ 21 requires exactly 129 positive multiplet projectors.

**[3/7 的少数多重态实现](papers/jain-three.md#channels)** · [证明](papers/jain-three.md#recovery)

闭壳 n ≥ 4 用 56 条线足够，统一覆盖 n ≥ 3 用 59 条足够。对 Nφ ≥ 21，要求所有人数同时保持四至十体逐阶模型的核，正多重态投影最少为 129。

[Derivation and certificates · 技术附录](supplement/README.md#k05)

## III · Charged sectors and composite fermions in Jain parent models · Jain 母模型的带电激发与复合费米子构型

### B01

**[Injectivity on two levels](papers/02-charged.en.md#injection)**

At fixed p ≥ 1, effective flux N<sub>φ</sub><sup>∗</sup> ≥ 0 and N ≥ N<sub>φ</sub><sup>∗</sup>+4, multiplication by Δᵖ followed by exact projection is injective on the full two-level CF space for either parity of N.

**[两层投影的单射性](papers/02-charged.md#injection)**

固定 p ≥ 1。有效磁通 N<sub>φ</sub><sup>∗</sup> ≥ 0、N ≥ N<sub>φ</sub><sup>∗</sup>+4 时，两层 CF 态乘 Δᵖ 再完全投影的映射单射。奇偶粒子数均适用。

[Lean 4 · B01](lean/COVERAGE.md#b01)

### B02

**[Inverting the lowest CF branches](papers/02-charged.en.md#inversion)**

From N = 2n at closure the lowest branches have dimensions C(n+d+1,2d) for d added flux units with 1 ≤ d ≤ n+1 and C(n+3−d,2d) for d removed with n ≥ 3d, d ≥ 1. CF amplitudes can be recovered for every p.

**[最低 CF 分支的反演](papers/02-charged.md#inversion)**

从 N = 2n 的闭壳加 d 个磁通，最低分支维数为 C(n+d+1,2d)，1 ≤ d ≤ n+1。减 d 个磁通时为 C(n+3−d,2d)，n ≥ 3d、d ≥ 1。对每个 p 均可恢复 CF 系数。

[Lean 4 · B02](lean/COVERAGE.md#b02)

### B03

**[Complete single-hole kernel](papers/02-charged.en.md#singlehole)**

For N = 2n+1, N<sub>φ</sub> = (2p+1)n−1 and n ≥ 4 the local kernel has 3n states. The upper-level hole, lower-level hole and hole dressed by a collective exciton contribute one angular momentum multiplet each, with n+2, n and n−2 states.

**[单准空穴的全部零模](papers/02-charged.md#singlehole)**

N = 2n+1、N<sub>φ</sub> = (2p+1)n−1、n ≥ 4 时，局域核恰有 3n 个态。上层空穴、下层空穴、带集体激子的空穴依次给 n+2、n、n−2 个态，各为一个角动量多重态。

[Lean 4 · B03](lean/COVERAGE.md#b03)

### B04

**[No single-quasiparticle zero mode](papers/02-charged.en.md#singleparticle)**

For N = 2n+1, N<sub>φ</sub> = (2p+1)n−2 and n ≥ 2 the local parent has trivial kernel. The lowest CF occupation (n−1,n+1,1) retains all n+3 states at L = (n+2)/2. This gives no energy ordering.

**[单准粒子扇区无零模](papers/02-charged.md#singleparticle)**

N = 2n+1、N<sub>φ</sub> = (2p+1)n−2、n ≥ 2 时局域母模型无零模。最低 CF 构型 (n−1,n+1,1) 投影后保留 L = (n+2)/2 的 n+3 个态。能谱排序待定。

[Lean 4 · B04](lean/COVERAGE.md#b04)

### B05

**[Two extra exciton branches](papers/02-charged.en.md#excitons)**

At N = 2n ≥ 8, N<sub>φ</sub> = p(2n−1)+n−1, coherent promotion from the second to the third CF level gives two extra zero-mode multiplets, L = n−2 and n−3, of total dimension 4n−8 modulo the full two-level image.

**[两条额外激子支](papers/02-charged.md#excitons)**

N = 2n ≥ 8、N<sub>φ</sub> = p(2n−1)+n−1 时，从第二层向第三层做相干提升，在完整两层 CF 像之外得到 L = n−2 和 n−3 两支零模，共 4n−8 个独立方向。

[Lean 4 · B05](lean/COVERAGE.md#b05)

### B06

**[Exact counts at small sizes](papers/02-charged.en.md#smallshells)**

For every p the N = 7 single hole has ten zero modes. Of the 60 states at N = 8 with two holes, the two-level occupations give 15+24+6 = 45, starting with 15 in the lowest branch. The remaining 15 form 2V₂ ⊕ V₁ ⊕ 2V₀.

**[小尺寸的逐自旋计数](papers/02-charged.md#smallshells)**

对每个 p，N = 7 的单空穴有 10 个零模。N = 8 的双空穴有 60 个零模，其中两层构型给 15+24+6 = 45 个，最低分支占前 15 个。两层像外另有 2V₂ ⊕ V₁ ⊕ 2V₀。

[Lean 4 · B06](lean/COVERAGE.md#b06)

### B07

**[Complete two-hole count](papers/02-charged.en.md#twoholes)**

With one added flux at N = 2n, the kernel has 11, 28, 60, 100, 144, 189 states for n = 2,…,7. For n ≥ 8 the lowest branch, two-level image and local kernel have dimensions C(n+2,2), C(2n+2,2), (9n²−11n+8)/2. See (B.30), (B.33) for spin multiplicities.

**[双空穴的完整计数](papers/02-charged.md#twoholes)**

N = 2n 闭壳加一个磁通，n = 2,…,7 时零模数依次为 11、28、60、100、144、189。n ≥ 8 时最低分支、两层像、局域核的维数为 C(n+2,2)、C(2n+2,2)、(9n²−11n+8)/2。式 (B.30)、(B.33) 给出各自旋重数。

### F03

**[Exact counting at any fixed number of holes](papers/02-charged.en.md#manyholes)**

On the sphere set N = 2s+h+4, N<sub>φ</sub><sup>∗</sup> = s+h for h holes. For s ≥ S(h) the lowest branch, two-level image and local kernel have dimensions C(s+h+3,h), C(N+h,h) and ∑<sub>r=0</sub><sup>h</sup> C(s+r−1,r) C(N+h−2r,h−r). The first factor is 1 at r = 0. Their ratio tends to 1 ∶ 2<sup>h</sup> ∶ 3<sup>h</sup> at fixed h. The proof gives spin multiplicities and a sufficient S(h).

**[固定任意空穴数的完整计数](papers/02-charged.md#manyholes)**

球面上 N = 2s+h+4，N<sub>φ</sub><sup>∗</sup> = s+h，h 为空穴数。s ≥ S(h) 时，最低分支、两层像、局域核的维数为 C(s+h+3,h)、C(N+h,h)、∑<sub>r=0</sub><sup>h</sup> C(s+r−1,r) C(N+h−2r,h−r)。r = 0 时第一因子取 1。固定 h，三者之比趋于 1 ∶ 2<sup>h</sup> ∶ 3<sup>h</sup>。正文给出角动量分解和充分阈值 S(h)。

### B08

**[Minimum number of promoted composite fermions](papers/02-charged.en.md#filtration)**

Fix p ≥ 1 and h ≥ 1 holes on a sphere. Span projected configurations with at most r particles promoted beyond the first two levels, then intersect with the kernel. Exactly h promotions are needed for full coverage at large size. The fraction added at step r tends to C(h,r)(1/3)<sup>r</sup>(2/3)<sup>h−r</sup>.

**[零模所需的最低升层人数](papers/02-charged.md#filtration)**

球面固定 p ≥ 1 和空穴数 h ≥ 1，先张成至多 r 人升出前两层的投影态，再与零模空间相交。充分大时全覆盖恰需 h 人。最低需 r 人的新维数占比趋于 C(h,r)(1/3)<sup>r</sup>(2/3)<sup>h−r</sup>。

### B09

**[The final singlet for eight electrons and two holes](papers/02-charged.en.md#eightcf)**

For N = 8, p = 2 and N<sub>φ</sub> = 17 on a sphere the two-level image has dimension 45. One promotion through Λ₂ gives 54 and unrestricted single promotions give 59, reached by Λ₃. The last L = 0 direction requires two promotions and Λ₂ suffices.

**[八电子双空穴中的最后一个单态](papers/02-charged.md#eightcf)**

球面 N = 8，p = 2，N<sub>φ</sub> = 17。两层像有 45 维。一人升到 Λ₂ 后交空间为 54 维，允许所有单人升层后为 59 维，升到 Λ₃ 已足够。最后一个 L = 0 方向需两人升层，升至 Λ₂ 即可。

[Lean 4 · B09](lean/COVERAGE.md#b09)

### G02

**[Third branch of a free torus quasihole](papers/02-charged.en.md#freetorushole)**

For even p ≥ 2, N = 2n+1 ≥ 9 and N<sub>φ</sub> = pN+n+1 at any shape and common electronic twist, the projected two-level image has dimension 2N<sub>φ</sub> and the unpinned local kernel has dimension 3N<sub>φ</sub>. Include all compatible internal twists and overall magnetic translations. The p filled-level determinants in the multiplier share a twist. Upper-level deletions span Nφ dimensions. Lower-level deletions add Nφ in the quotient.

**[环面自由单空穴的第三支](papers/02-charged.md#freetorushole)**

正偶数 p，N = 2n+1 ≥ 9，N<sub>φ</sub> = pN+n+1。任意形状及共同电子扭转下，两层投影像有 2N<sub>φ</sub> 维，未钉扎局域核有 3N<sub>φ</sub> 维。允许所有相容的内部扭转与整体磁平移。乘子的 p 份满层行列式取同一扭转。上层删轨张成 Nφ 维，下层删轨在商中再贡献 Nφ 维。

### G03

**[Higher levels for a torus quasihole](papers/02-charged.en.md#toruspromotion)**

Under G02 a single promotion through level ⌊pN N<sub>φ</sub>/(n+1)⌋ suffices. Outside a discrete exceptional set of shapes, a single promotion restricted to Λ₂ adds no zero modes beyond the two-level image.

**[环面单空穴所需的高层构型](papers/02-charged.md#toruspromotion)**

在 G02 的条件下，一人升层至多到 ⌊pN N<sub>φ</sub>/(n+1)⌋ 即可覆盖。除形状参数的离散例外集外，单人只升至 Λ₂ 不能给出两层像外的新零模。

### C01

**[Many-hole bound for positive terms](papers/02-charged.en.md#support)**

Use flux-independent linear conditions on highest weights. If each positive term kills all sufficiently large closed shells, two holes have at least (9n²−11n+8)/2 zero modes for n ≥ 4. At fixed hole number Nₕ the dimension ratio to the two-level image has limit inferior at least (3/2)<sup>Nₕ</sup>. See (B.44), (B.57).

**[局域正项的多空穴下界](papers/02-charged.md#support)**

取与磁通无关的最高权线性条件。若相应正项逐项湮灭所有充分大的闭壳，则 n ≥ 4 时双空穴至少有 (9n²−11n+8)/2 个零模。固定空穴数 Nₕ，零模与两层投影像的维数比下极限至少为 (3/2)<sup>Nₕ</sup>。见 (B.44)、(B.57)。

[Lean 4 · C01](lean/COVERAGE.md#c01)

### C02

**[Degeneracy with signed terms](papers/02-charged.en.md#locality)**

Assume rotation invariance and fixed body and relative angular momentum cutoffs. Up to scalars, each local matrix entry in fixed highest-weight bases follows one algebraic branch in flux with no separate N dependence. If all large closed shells are eigenstates, at large n at least 3n one-hole and (9n²−11n+8)/2 two-hole states share the respective energies, which need not be minimal.

**[允许正负抵消时的简并](papers/02-charged.md#locality)**

旋转不变，体数与相对角动量截断固定。除标量外，每个局域矩阵元在固定最高权基下沿同一磁通代数函数分支，不另依赖 N。若所有充分大的闭壳态都是本征态，则充分大时单、双空穴各至少有 3n、(9n²−11n+8)/2 个态同能。此能量未必最低。

[Lean 4 · C02](lean/COVERAGE.md#c02)

### B10

**[Highest level needed by a single exciton](papers/02-charged.en.md#levelcost)** · [Proof](papers/02-charged.en.md#promotionproof)

For two holes at 2/5 with N = 2n, Nφ = 5n−3 and n ≥ 12, at most one promotion gives 4n²−n−6 zero modes. The smallest level ceiling for this span is n−4 counting from zero. The last (n−4)(n−5)/2 directions require two promotions.

**[两层单激子所需的最高层号](papers/02-charged.md#levelcost)** · [证明](papers/02-charged.md#promotionproof)

2/5 双空穴 N = 2n、Nφ = 5n−3、n ≥ 12。至多一人升层的累计零模有 4n²−n−6 维。张满它的最小最高层号为 n−4（从零起）。余下 (n−4)(n−5)/2 维要升两人。

[Derivation and certificates · 技术附录](supplement/README.md#b10)

### L01

**[Fourth single-hole branch at 3/7](papers/02-charged.en.md#fourth)** · [Proof](papers/02-charged.en.md#characters)

At N = 3m−1, Nφ = 7m−7 and m ≥ 4, the ten-body kernel has dimension 4m−2 versus 3m for ordinary holes. A coherent combination at occupations (m−2,m,m,1) adds a fourth spin-(m−3)/2 branch.

**[3/7 单空穴的第四支](papers/02-charged.md#fourth)** · [证明](papers/02-charged.md#characters)

球面 N = 3m−1、Nφ = 7m−7、m ≥ 4。十体模型零模 4m−2 维，前三层单洞有 3m 维。第四支自旋 (m−3)/2 来自占据 (m−2,m,m,1) 的相干组合。

[Derivation and certificates · 技术附录](supplement/README.md#l01)

### L02

**[Fixed-hole counts at 3/7](papers/02-charged.en.md#many)** · [Proof](papers/02-charged.en.md#holecharacters)

For fixed h, N = 3m−h and Nφ = 7m−2h−5, the lowest branch, ordinary image and ten-body kernel approach the dimension ratio 1 ∶ 3ʰ ∶ 4ʰ. Full spin characters are given for h = 2, 3 and sufficiently large m.

**[3/7 固定空穴数的计数](papers/02-charged.md#many)** · [证明](papers/02-charged.md#holecharacters)

固定 h，N = 3m−h、Nφ = 7m−2h−5。最低分支、三层投影像、十体核的维数比趋于 1 ∶ 3ʰ ∶ 4ʰ。h = 2,3 时给出充分大 m 的完整自旋分解。

[Derivation and certificates · 技术附录](supplement/README.md#l02)

### L03

**[One quasiparticle at 3/7](papers/02-charged.en.md#particle)** · [Proof](papers/02-charged.en.md#particleproof)

At N = 3m+1, Nφ = 7m−3 and m ≥ 3, the combined nine- and ten-body kernel is empty. Projection preserves the lowest CF spin (m+3)/2. The ten-body term by itself suffices for m ≥ 4.

**[3/7 的单准粒子](papers/02-charged.md#particle)** · [证明](papers/02-charged.md#particleproof)

N = 3m+1、Nφ = 7m−3、m ≥ 3。九加十体核为零。最低 CF 构型投影后保留完整自旋 (m+3)/2。十体单项的无核结论从 m = 4 起。

[Derivation and certificates · 技术附录](supplement/README.md#l03)

### L04

**[Spectral weight of the quasiparticle trial state](papers/02-charged.en.md#spectral)** · [Proof](papers/02-charged.en.md#moments)

With both terms of L03 in the labelled coefficient norm scaled by Nφ to the power −104, for each fixed r a positive weight stays outside any r sufficiently narrow energy windows at large size. Width and bound can depend on r. No practical overlap bound is inferred.

**[单准粒子试探态的谱权重](papers/02-charged.md#spectral)** · [证明](papers/02-charged.md#moments)

在 L03 中按标号单项式系数范数定义两项并同乘 Nφ 的负 104 次幂。固定任意正整数 r，充分大时任意 r 个等宽小能窗外仍有正的尺寸一致权重，窗宽和下界可依赖 r。未给实用数值。

[Derivation and certificates · 技术附录](supplement/README.md#l04)

### JK09

**[Quasihole counting for three projection prescriptions](papers/02-charged.en.md#fluxholes)** · [Proof](papers/02-charged.en.md#fluxholesproof)

For two filled levels on the sphere take N=2n≥4 and fixed positive even p, with limiting filling 2/(2p+1). Adding a fixed number δ<sub>φ</sub>≥1 of flux quanta gives h=2δ<sub>φ</sub> holes. For each of JK, full projection and one-factor HC, the dimensions of the lowest CF branch, the projected two-level hole space and the full kernel approach the ratio 1 ∶ 2<sup>h</sup> ∶ 3<sup>h</sup>. Angular momentum counts hold for every closed shell with one added flux quantum. For larger increments, n≥13δ<sub>φ</sub>−1 suffices for the counting formula.

**[三种投影的准空穴计数](papers/02-charged.md#fluxholes)** · [证明](papers/02-charged.md#fluxholesproof)

球面两层闭壳 N=2n≥4，固定正偶数 p，极限填充为 2/(2p+1)。固定增加的磁通数 δ<sub>φ</sub>≥1，空穴数 h=2δ<sub>φ</sub>。对 JK、完全投影和单幂 HC 中的每一种，最低 CF 支、两层留洞的投影像、完整零模空间的维数比各趋于 1 ∶ 2<sup>h</sup> ∶ 3<sup>h</sup>。增加一个磁通的角动量计数覆盖每个闭壳，增加两个或更多磁通时，n≥13δ<sub>φ</sub>−1 是计数公式的充分条件。

[Derivation and certificates · 技术附录](supplement/README.md#jk09)

### JK10

**[Maximum overlap of complete quasihole spaces](papers/02-charged.en.md#kernelangles)** · [Proof](papers/02-charged.en.md#kernelanglesproof)

For two filled levels on the sphere take N=2n and fix positive even p and 0&lt;ε&lt;1/10. The number of added flux quanta δ<sub>φ</sub> may vanish or grow with N, subject to 0≤δ<sub>φ</sub>/N≤1/10−ε. On sufficiently large shells and for t,u∈[3,4], the maximum overlap amplitude between the two full kernels is at most exp[−cN(t−u)²], with c&gt;0 independent of N, added flux and t,u. With one added flux quantum and N≥14 the kernels for distinct real t,u≥3 intersect trivially.

**[完整准空穴空间的最大重叠](papers/02-charged.md#kernelangles)** · [证明](papers/02-charged.md#kernelanglesproof)

球面两层闭壳 N=2n，固定正偶数 p 和 0&lt;ε&lt;1/10。增加的磁通数 δ<sub>φ</sub> 可为零，也可随 N 增长，要求 0≤δ<sub>φ</sub>/N≤1/10−ε。在充分大闭壳上，参数 t,u∈[3,4] 的两个完整零模空间之间，最大重叠振幅至多 exp[−cN(t−u)²]，c&gt;0 与 N、额外磁通及 t,u 无关。只增加一个磁通且 N≥14 时，不同实参数 t,u≥3 对应的两核交集为零。

[Derivation and certificates · 技术附录](supplement/README.md#jk10)

## IV · The locality cost of exact Landau-level projection · 完全投影与局域相互作用的代价

### F04

**[Body order required to select the lowest branch](papers/03-schur.en.md#particlesupport)**

With s,h ≥ 1 as in F03, the lowest branch and the full two-level image have the same k-particle support for k ≤ ⌊s/(p+1)⌋. For s ≥ S(h) the entire local kernel shares this support. A sum of positive terms selecting either CF space as its kernel needs body order at least 1+⌊s/(p+1)⌋, even with size-dependent coefficients and arbitrary orbital range.

**[选出最低分支所需的体数](papers/03-schur.md#particlesupport)**

取 F03 的 s,h ≥ 1。k ≤ ⌊s/(p+1)⌋ 时，最低分支与两层像的 k 粒子支撑相同。s ≥ S(h) 时整个局域核也有相同支撑。要用半正定项之和恰好选出最低分支或两层像，最高体数至少为 1+⌊s/(p+1)⌋。允许系数随尺寸变化，轨道范围任意。

### F06

**[Projection changes the minimum order for particle support](papers/03-schur.en.md#orderjump)**

Take even N ≥ 2(p+1)k+4 on a sphere, p ≥ 1 and k ≥ 3. Keep k particles and all orbitals of the closed shell. The minimum order of positive terms selecting the particle support is two before full projection and k after projection.

**[完全投影改变粒子支撑的最低体数](papers/03-schur.md#orderjump)**

球面闭壳 N 为偶数，p ≥ 1，k ≥ 3，N ≥ 2(p+1)k+4。保留 k 人及全部轨道，用半正定项精确选出粒子约化态的支撑。完全投影前所需最低体数为 2，投影后为 k。

### D01

**[Static effective operator](papers/03-schur.en.md#elimination)**

Use pair contacts through relative degree p−1 in two degenerate physical Landau levels. Minimization at fixed LLL amplitude gives S = A − B D⁺ B†. At p = 2 we use TK normalization.

**[静态有效算符](papers/03-schur.md#elimination)**

两条简并物理朗道能级上的两体接触项取相对总次数至 p−1 的全部系数。固定全 LLL 振幅做极小化，得到 S = A − B D⁺ B†。p = 2 取 TK 定标。

[Lean 4 · D01](lean/COVERAGE.md#d01)

### D02

**[Exact kernel after elimination](papers/03-schur.en.md#kernel)**

For N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−p(N−1) ≥ 0, ker S equals the full projected two-level CF space, of dimension C(2N<sub>φ</sub><sup>∗</sup>+4,N) if N ≥ N<sub>φ</sub><sup>∗</sup>+4. For n ≥ 2 there is a unique closed shell, both hole branches with (n+2)+n states and no single-quasiparticle zero mode.

**[消元后的精确零模](papers/03-schur.md#kernel)**

有效磁通 N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−p(N−1) ≥ 0 时，ker S 是整个两层 CF 投影像。N ≥ N<sub>φ</sub><sup>∗</sup>+4 时维数为 C(2N<sub>φ</sub><sup>∗</sup>+4,N)。n ≥ 2 时闭壳唯一，单空穴保留两支共 (n+2)+n 个态，单准粒子无零模。

[Lean 4 · D02](lean/COVERAGE.md#d02)

### D03

**[Nonadditivity at infinite separation](papers/03-schur.en.md#sphere)**

At fixed particle number five, normalizing the planar pair pseudopotential V<sub>p−1</sub> to one, the mixed energy difference at opposite poles tends to δₚ > 0. At p = 2 it is 54130344250743 / 935358180945625. This is not a bulk gap.

**[无限远仍有能量差](papers/03-schur.md#sphere)**

固定五个粒子，按平面极限下二体赝势 V<sub>p−1</sub> = 1 定标，球面两极的混合能量差趋于 δₚ > 0。p = 2 的精确值为 54130344250743 / 935358180945625。此极限不测量热力学能隙。

[Lean 4 · D03](lean/COVERAGE.md#d03)

### D04

**[Long-range four- and five-body widths](papers/03-schur.en.md#plane)**

The connected planar five-body spectral width has limit inferior at least δₚ > 0. For p ≥ 3 the four-body widths also have strictly positive limit inferior. At p = 2 the five-body width exceeds 0.05787 for every M ≥ 200.

**[四体和五体的长程谱宽](papers/03-schur.md#plane)**

平面不可约五体块谱宽的下极限至少为 δₚ > 0。p ≥ 3 时不可约四体的谱宽下极限也严格为正。p = 2 的五体谱宽在所有 M ≥ 200 大于 0.05787。

[Lean 4 · D04](lean/COVERAGE.md#d04)

### D05

**[First persistent spectral width](papers/03-schur.en.md#threshold)**

The connected three-body term vanishes at M ≥ 3p+8. Four-body terms decay exponentially at p = 1, 2. The first persistent width after static elimination occurs at order five for p = 1, 2 and at order four for p ≥ 3.

**[首次不衰减的体数](papers/03-schur.md#threshold)**

三体不可约项在 M ≥ 3p+8 恒为零。p = 1、2 时四体项指数衰减。故静态消元后谱宽不衰减的最低体数在 p = 1、2 时为五，p ≥ 3 时为四。

[Lean 4 · D05](lean/COVERAGE.md#d05)

### D06

**[Even and odd four-body limits](papers/03-schur.en.md#widths)**

For the contacts (D.2) at every p ≥ 3, finite pair matrices determine both limits. At fermionic 2/9 the four-body spectral width tends to 19684/39429 for even M and 5453/217646 for odd M.

**[四体谱宽的两个极限](papers/03-schur.md#widths)**

对式 (D.2) 和每个 p ≥ 3，两个极限都由有限对矩阵给出。在费米 2/9，偶数 M 的四体谱宽趋于 19684/39429，奇数 M 时趋于 5453/217646。

[Lean 4 · D06](lean/COVERAGE.md#d06)

### D07

**[Finite thresholds for width bounds](papers/03-schur.en.md#envelopes)**

The bounds in (D.47) give computable sufficient thresholds for the widths to exceed half the respective cluster differences. They apply to five bodies for p ≥ 1 and four for p ≥ 3. At 2/9 these are M = 130 for four bodies and M = 253 for five. The thresholds need not be optimal.

**[谱宽正下界的有限起点](papers/03-schur.md#envelopes)**

式 (D.47) 给出谱宽超过对应分簇能量差一半的充分阈值。五体适用于 p ≥ 1，四体适用于 p ≥ 3。2/9 时四体从 M = 130、五体从 M = 253 起成立。阈值未必最优。

### M01

**[Frustration-free selection of a 3/7 hole](papers/03-schur.en.md#selectioncost)** · [Proof](papers/03-schur.en.md#commonslices)

On the L01 sphere with m ≥ 2k+3, positive terms of order at most k annihilating the whole top branch also kill all 4m−2 modes. Exact frustration-free selection of the top branch costs order linear in N.

**[3/7 单空穴的逐项选态下界](papers/03-schur.md#selectioncost)** · [证明](papers/03-schur.md#commonslices)

在 L01 的球面上，m ≥ 2k+3 时，使最高层整支逐项零能的至多 k 体局部正项也湮灭全部 4m−2 个零模。单独选出最高层整支所需体数随 N 线性增长。

[Derivation and certificates · 技术附录](supplement/README.md#m01)

### M02

**[Static elimination from three electronic Landau levels](papers/03-schur.en.md#static)** · [Proof](papers/03-schur.en.md#threeranks)

For the stated two-body projector model on the sphere the static Schur kernel at nonnegative effective flux is the projected ordinary three-level CF image. At N = 3n, n ≥ 3 the dimensions at fluxes 7n−6, 7n−5 and 7n−4 are 0, 1 and C(3n+3,3).

**[三条电子朗道能级的静态消元](papers/03-schur.md#static)** · [证明](papers/03-schur.md#threeranks)

球面指定二体投影模型的静态 Schur 补在非负有效磁通的核为前三层普通 CF 投影像。闭壳 n ≥ 3 在 Nφ = 7n−6、7n−5、7n−4 的维数依次为 0、1、C(3n+3,3)。

[Derivation and certificates · 技术附录](supplement/README.md#m02)

### M03

**[Spectral width at large separation](papers/03-schur.en.md#persistent)** · [Proof](papers/03-schur.en.md#threeclusters)

In the plane and at large relative degree, the irreducible five-body width for M02 vanishes. Every fixed order from six on has positive lower limiting width. The two-level onset at 2/5 occurs at five.

**[不可约项的远距谱宽](papers/03-schur.md#persistent)** · [证明](papers/03-schur.md#threeclusters)

M02 的包含排除不可约项在平面固定大相对次数块中，五体谱宽趋零，每个固定六体及以上体数的谱宽下极限为正。两层 2/5 首次出现该现象的体数为五。

[Derivation and certificates · 技术附录](supplement/README.md#m03)

### M04

**[Global cost of approximating the static operator](papers/03-schur.en.md#approximation)** · [Proof](papers/03-schur.en.md#globalproof)

On the 3/7 closed shells exact representation of M02 costs Θ(N) bodies. For fixed k ≥ 2 the best operator-norm error through order k on the full electronic LLL is Θ(N) in units of the pair projector.

**[闭壳静态算符的整体近似代价](papers/03-schur.md#approximation)** · [证明](papers/03-schur.md#globalproof)

3/7 闭壳上精确表示 M02 需要 Θ(N) 体。固定 k ≥ 2，整个电子 LLL 上的最佳至多 k 体算符范数误差为 Θ(N)，二体投影本征值取 1。

[Derivation and certificates · 技术附录](supplement/README.md#m04)

## V · Edge zero modes and entanglement ranks of Jain states · Jain 态的边缘零模与纠缠秩

### H03

**[Paired contribution to low disk counts](papers/05-edge.en.md#diskbound)**

For even p ≥ 2, finite nonzero t, fixed offset j and disk size m > 4j+2+5⌊1+√(1+4j)⌋, the regular count is the two-partition coefficient in (V.3). Only t = 2/3 adds the paired series. At even m this gives 3/2 of the regular count.

**[圆盘低阶零模的配对分支](papers/05-edge.md#diskbound)**

正偶数 p、有限非零 t、固定偏移 j，圆盘电子数 m > 4j+2+5⌊1+√(1+4j)⌋。普通分支的计数为 (V.3) 的双分拆级数系数。仅 t = 2/3 时另加配对级数。偶数 m 的完整计数在该点为普通计数的 3/2。

[Lean 4 · H03](lean/COVERAGE.md#h03)

### F07

**[Low-order ranks for three entanglement cuts](papers/05-edge.en.md#schmidt)** · [Proof](papers/05-edge.en.md#cutsproof)

For the regular spherical state with even p ≥ 2 and fixed finite nonzero t, at each fixed low offset j and with both sides large, the particle, polar-cap and polar-orbital ranks equal coefficient j of the regular series in (V.3). The orbital count h must differ from (2p+1)k/2 by a bounded amount for k retained particles.

**[三种切割下的低阶纠缠秩](papers/05-edge.md#schmidt)** · [证明](papers/05-edge.md#cutsproof)

球面正偶数 p，固定有限非零 t，普通闭壳态。固定低阶角动量偏移 j，两侧均足够大时，粒子、球冠和极区轨道切割的秩均为 (V.3) 中普通分支的第 j 项系数。轨道数 h 与 (2p+1)k/2 之差须有界，k 是保留人数。

### F05

**[Body-order lower bound in an orbital window](papers/05-edge.en.md#window)**

On a sphere at even p ≥ 2, first take a sufficiently large Jain closed shell for each fixed polar window of ℓ orbitals. The minimum order of a common number-conserving Hamiltonian with kernel equal to the Schmidt support across all sectors satisfies liminf b<sub>ℓ</sub>/√ℓ ≥ 2, including signed terms.

**[轨道窗内的体数下界](papers/05-edge.md#window)**

正偶数 p 的球面闭壳 Jain 态。固定 ℓ 个极区轨道，先取足够大球面。一个守粒子数的哈密顿量同时在所有粒子数扇区以 Schmidt 支撑为核所需最低体数 b<sub>ℓ</sub> 满足 liminf b<sub>ℓ</sub>/√ℓ ≥ 2。允许正负抵消。

[Lean 4 · F05](lean/COVERAGE.md#f05)

### F08

**[Low particle and orbital ranks at 3/7](papers/05-edge.en.md#threecuts)** · [Proof](papers/05-edge.en.md#threeproof)

For the stated size and cut bounds on the 3/7 sphere, low PES and OES magnetic blocks have equal rank. Counts begin 1, 9, 27, 82, 207 for a multiple of three retained particles and 3, 12, 42, 111, 279 otherwise.

**[三层的低阶粒子与轨道纠缠秩](papers/05-edge.md#threecuts)** · [证明](papers/05-edge.md#threeproof)

球面 3/7 闭壳的两侧人数与轨道切口满足给定界时，低阶 PES 和 OES 的磁量子数块秩相同。保留人数模 3 为 0 时起始为 1、9、27、82、207，否则为 3、12、42、111、279。

[Derivation and certificates · 技术附录](supplement/README.md#f08)

## VI · Twist response, pinning and transport on the torus · 环面上的扭转响应、准空穴钉扎与输运

### G01

**[Densest zero modes on a torus](papers/04-torus.en.md#torus)**

For even p ≥ 2 let D = 2p+1 and N = 2n ≥ 6. On every flat torus with arbitrary electronic boundary twists, the magnetic translates of a fully projected Jain state span the D-dimensional local kernel at N<sub>φ</sub> = Dn. There are no zero modes below this flux.

**[环面上的最密零模](papers/04-torus.md#torus)**

偶数 p ≥ 2，D = 2p+1，N = 2n ≥ 6。对任意平直环面和电子边界扭转，N<sub>φ</sub> = Dn 时完全投影 Jain 态的磁平移张成局域核，维数恰为 D。更低磁通无零模。

### G04

**[Local pins for upper-level holes](papers/04-torus.en.md#pinning)**

With p,D as in G01 take N = 2b+h, m = b+h, N<sub>φ</sub> = pN+m and b ≥ 3. Two- and three-body pins at h prescribed upper-level holes, with multiplicities for collisions, leave exactly D zero modes. Their span over all positions has dimension (N<sub>φ</sub>/m) C(m,h). For the complete unpinned single-hole kernel see G02.

**[上层空穴的局域钉扎](papers/04-torus.md#pinning)**

取 G01 的 p、D，N = 2b+h，m = b+h，N<sub>φ</sub> = pN+m，b ≥ 3。指定 h 个上层空穴的位置，允许重合并按重数施加条件。加上二、三体钉扎后核维数恰为 D。所有位置的解张成 (N<sub>φ</sub>/m) C(m,h) 维空间。撤去钉扎后的单空穴完整核见 G02。

### G05

**[Selecting the Λ levels of pinned holes](papers/04-torus.en.md#layers)**

At the flux of G04, apply pair pins at h ≥ 1 distinct sites and add three-body pins at s of them. For b ≥ max(3,h+1) the full kernel has dimension 2<sup>h−s</sup>D. Two holes at 2/5 leave 20, 10 and 5 states in turn.

**[选择钉扎空穴的 Λ 能级](papers/04-torus.md#layers)**

在 G04 的磁通下，h ≥ 1 个互异位置均加二体钉扎，其中 s 处再加三体钉扎。b ≥ max(3,h+1) 时完整零模维数为 2<sup>h−s</sup>D。2/5 的两个空穴依次留下 20、10、5 个零模。

### I01

**[Twist response and local indistinguishability](papers/04-torus.en.md#locality)**

The closed-shell twist Chern number has magnitude 2. Modular matrices are projective, with T² at odd flux and zero twist. At fixed p, h, torus shape and magnetic length, two states in the same D-dimensional closed-shell or fully pinned G04 kernel have reduced density matrices on a fixed physical disk within C exp[−c N<sub>φ</sub><sup>2/3</sup>(log N<sub>φ</sub>)<sup>1/3</sup>] in trace norm.

**[环面扭转响应与局域不可区分性](papers/04-torus.md#locality)**

G01 的闭壳扭转陈数绝对值为 2。给出射影模变换，奇磁通零扭转使用 T²。闭壳或 G04 全钉扎时，在同一组位置的 D 维核中任意两个态，固定物理圆盘上的约化态迹范数差至多为 C exp[−c N<sub>φ</sub><sup>2/3</sup>(log N<sub>φ</sub>)<sup>1/3</sup>]。固定 p、h、环面形状和磁长。

### I02

**[Geometric charge pump of a pinned quasihole](papers/04-torus.en.md#pump)**

Move one site straight around the first cycle without collisions. With equal weights and the first twist averaged, the pumped charge has magnitude e/D in every G05 space. For full G04 pins it approaches that value exponentially for any twist and initial state at fixed h, p and shape. Take the adiabatic limit at each size first.

**[钉扎准空穴的几何电荷泵](papers/04-torus.md#pump)**

一个位置沿第一周期直线绕行并避开其他位置。G05 各空间等权并对第一扭转平均，泵送电荷大小恰为 e/D。G04 的全钉扎空间在固定 h、p、环面形状下，对任意扭转和初态以指数精度趋于该值。逐尺寸先取绝热极限。

### I03

**[Moving one of two defects at the paired point](papers/04-torus.en.md#paired)**

At six-body parameter t = 2/3, N = 4k+1, k ≥ 2 and N<sub>φ</sub> = 2kD+p+1, two distinct pair pins select 4D states. Fix one site and move the other as in I02. The geometric pumped charge approaches e/(2D) in magnitude exponentially for any initial state and twist.

**[配对点两枚缺陷的单点泵送](papers/04-torus.md#paired)**

六体参数 t = 2/3，N = 4k+1，k ≥ 2，N<sub>φ</sub> = 2kD+p+1。两个异位二体钉扎选出 4D 维零模。固定一个点，另一点按 I02 绕行，对任意初态和扭转，几何泵送电荷大小以指数精度趋于 e/(2D)。

### I04

**[Exchange of two holes on a specified path](papers/04-torus.en.md#exchange)**

For two G04 upper-level holes at fixed center, move the relative coordinate counterclockwise along half the boundary of the centered fundamental parallelogram. After the finite-size adiabatic limit and background subtraction, the exchange matrix tends exponentially to exp[iπ(p+1)/D] I<sub>D</sub>. Path independence is open.

**[指定路径的双空穴交换](papers/04-torus.md#exchange)**

G04 的两个上层空穴固定质心，相对坐标沿原点居中的基本平行四边形边界逆时针走半圈。先取有限尺寸绝热极限，扣除均匀磁场背景后交换矩阵以指数精度趋于 exp[iπ(p+1)/D] I<sub>D</sub>。未证明路径无关。

### I05

**[Equal mean Chern response at different ranks](papers/04-torus.en.md#twists)** · [Proof](papers/04-torus.en.md#twistproof)

On the 3/7 torus at n ≥ 4 the absolute twist Chern numbers of the Jain seven and the full 77 of N01 are 3 and 33. Each divided by its own rank gives 3/7.

**[不同简并度给出相同平均陈数](papers/04-torus.md#twists)** · [证明](papers/04-torus.md#twistproof)

3/7 环面闭壳 n ≥ 4，Jain 七维与 N01 的完整 77 维扭转陈数绝对值为 3 和 33，除以各自维数同为 3/7。

[Derivation and certificates · 技术附录](supplement/README.md#i05)

### I06

**[Geometry and stationary modes of a pinned 3/7 hole](papers/04-torus.en.md#pinned)** · [Proof](papers/04-torus.en.md#vacancies)

On the torus at N = 3n−1, Nφ = 7n−2 and n ≥ 3 the ordinary triple pin leaves seven top-level states in the ordinary projected image with absolute mixed Chern number one. The free kernel has dimension at least 11Nφ and the pinned one at least 6Nφ+21, with at least 6Nφ stationary directions common to all positions. A separate averaged e/7 pump for the top branch requires isolation.

**[三层空穴的几何响应与不动分支](papers/04-torus.md#pinned)** · [证明](papers/04-torus.md#vacancies)

环面 N = 3n−1、Nφ = 7n−2、n ≥ 3。普通三人钉扎在投影普通空穴像中留下最高层七维，混合陈数绝对值为 1。未钉扎的核至少 11Nφ 维，钉扎后至少 6Nφ+21 维，其中至少 6Nφ 维对所有位置不动。单独解释最高层的 e/7 平均泵需要隔离该丛。

[Derivation and certificates · 技术附录](supplement/README.md#i06)

### JK11

**[Densest torus kernels for three projections](papers/04-torus.en.md#densest)** · [Proof](papers/04-torus.en.md#seedproof)

Fix a torus and common electronic twists on both cycles. Let p be positive and even, N=2n≥6, N<sub>φ</sub><sup>∗</sup>=n and N<sub>φ</sub>=(2p+1)n. Retain all center-of-mass factors and choose any compatible split of the twists. For two filled Λ levels, corrected columnwise Pu–Wu–Jain projection, full projection and the specified one-factor HC prescription correspond to t=3, 3+1/p and 4, respectively. In each case the orbit of one seed under both elementary collective magnetic translations spans the full (2p+1)-dimensional densest zero-mode space of the corresponding local Hamiltonian. The first two spaces intersect trivially.

**[环面上三种投影的完整最密核](papers/04-torus.md#densest)** · [证明](papers/04-torus.md#seedproof)

在同一环面上固定两个周期的共同电子扭转。取正偶数 p，N=2n≥6，N<sub>φ</sub><sup>∗</sup>=n，N<sub>φ</sub>=(2p+1)n。保留所有质心因子，任选相容的扭转分配。对两条满 Λ 层，Pu–Wu–Jain 修正逐列投影、完全投影和指定的单幂 HC 分别对应 t=3、3+1/p、4。每种处方只需一份种子，其在两个基本整体磁平移下的轨道就张满相应局域母哈密顿量的 2p+1 维最密零模空间。前两个空间的交集为零。

[Derivation and certificates · 技术附录](supplement/README.md#jk11)

## VII · Excess zero modes and gapless excitations at 3/7 · 3/7 母模型的额外零模与闭隙

### N01

**[Full kernels for three torus contact models](papers/torus-three.en.md#seventyseven)** · [Proof](papers/torus-three.en.md#ranks)

At N = 3n, Nφ = 7n and n ≥ 4 the ten-body, combined and full contact kernels coincide at all shapes and twists. The 77 dimensions contain the Jain seven and a 70-dimensional algebraic complement with a paired 14. Lower flux has no zero modes.

**[三种环面接触模型的完整核](papers/torus-three.md#seventyseven)** · [证明](papers/torus-three.md#ranks)

N = 3n、Nφ = 7n、n ≥ 4。任意形状与扭转，十体、九加十体及逐阶接触模型同有 77 维核，含 Jain 七维。更低磁通无零模。70 维代数补内含 14 维配对支。

[Derivation and certificates · 技术附录](supplement/README.md#n01)

### N02

**[Three-electron local discrimination](papers/torus-three.en.md#distinguish)** · [Proof](papers/torus-three.en.md#distinctionproof)

At fixed shape and magnetic length a three-body test in a fixed disk separates the Jain seven from their orthogonal complement in the kernel by a constant. For bounded disk tests of fixed body order, differences within the seven and matrix elements across sectors are O(exp(−cN)).

**[三电子局域测量区分简并态](papers/torus-three.md#distinguish)** · [证明](papers/torus-three.md#distinctionproof)

固定形状和磁长。Jain 七维与核内正交补可由固定物理盘中的三体实验以常数信号区分。对固定体数的有界盘内测量，七维内差异与跨支矩阵元均为 O(exp(−cN))。

[Derivation and certificates · 技术附录](supplement/README.md#n02)

### N03

**[Long-wavelength low-energy states](papers/torus-three.en.md#waves)** · [Proof](papers/torus-three.en.md#density)

At fixed shape, magnetic length and contact strengths the first positive energy above N01 is at most C/N² for the ten-body and combined models and C/N for the full contact model. Small nonzero momenta give quartic and quadratic variational bounds.

**[原模型的低能长波态](papers/torus-three.md#waves)** · [证明](papers/torus-three.md#density)

固定形状、磁长及局域强度。N01 的完整核以上，十体及九加十体第一正能量至多 C/N²，逐阶模型至多 C/N。小非零波矢给出四次、二次变分上界。

[Derivation and certificates · 技术附录](supplement/README.md#n03)

### N04

**[Low-energy multiplicity bound](papers/torus-three.en.md#counting)** · [Proof](papers/torus-three.en.md#multiplicity)

For the first two models in N03 and A/N² ≤ E ≤ bN, the logarithm of the number of states with total energy at most E including zeros and multiplicities is at least c(N²E)^(1/3).

**[低能态数的下界](papers/torus-three.md#counting)** · [证明](papers/torus-three.md#multiplicity)

对 N03 的前两个模型，A/N² ≤ E ≤ bN 时，含零模和重数的总能量不超过 E 的态数的对数满足下界 ≥ c(N²E)^(1/3)。

[Derivation and certificates · 技术附录](supplement/README.md#n04)

### N05

**[A thirteen-body channel selects seven states](papers/torus-three.en.md#thirteen)** · [Proof](papers/torus-three.en.md#line)

On sufficiently large closed shells of fixed shape a positive thirteen-electron channel of relative degree 174 selects just the Jain seven in N01. One center or a uniform integral suffices. The corrected bulk gap is open.

**[十三体相对通道选出七维](papers/torus-three.md#thirteen)** · [证明](papers/torus-three.md#line)

固定形状的充分大闭壳上，加一个正的十三电子相对次数 174 通道可将 N01 的全核缩至 Jain 七维。单点和均匀积分均可。修正模型的体能隙未定。

[Derivation and certificates · 技术附录](supplement/README.md#n05)

## VIII · Pairing coexistence and bulk energy under a six-body contact · 六体接触相互作用下的配对共存与体能量

### H01

**[Six-body direction and spherical closed-shell degeneracy](papers/06-pairing.en.md#interpolation)**

For even p ≥ 2, D = 2p+1, N = 2n ≥ 6 and N<sub>φ</sub> = Dn−p−2, the spherical kernel of H(t), including infinity, has dimension one except at t = 2/3 with N = 4k+2 ≥ 10. There the regular and paired states span a two-dimensional kernel.

**[六体方向与球面闭壳简并](papers/06-pairing.md#interpolation)**

正偶数 p，D = 2p+1，N = 2n ≥ 6，N<sub>φ</sub> = Dn−p−2。曲线 H(t) 含无穷远点，零模维数为一，唯一例外为 t = 2/3 且 N = 4k+2 ≥ 10，此时普通态和配对态张成二维核。

[Lean 4 · H01](lean/COVERAGE.md#h01)

### H04

**[Four- and seven-body selection](papers/06-pairing.en.md#seven)**

Within the two-dimensional kernel of H01 the four-body contact A leaves only the paired state and the seven-body contact B only the regular state. Both use fixed local Taylor coefficients.

**[四体和七体接触选支](papers/06-pairing.md#seven)**

在 H01 的二维核内，四体接触 A 单独留下配对态，七体接触 B 单独留下普通态。两种选择均使用固定的局部 Taylor 系数。

[Lean 4 · H04](lean/COVERAGE.md#h04)

### H05

**[Bulk local signals and a cusp](papers/06-pairing.en.md#limit)**

At the coexistence sizes of H01 both nonzero responses have positive lower bounds per electron at large size. At filling 2/D with matched magnetic units the sphere and fixed-shape torus have the same limiting energy per electron. For H(2/3)+gA the right derivative at g = 0 is zero and the left derivative is strictly positive.

**[局部信号的体极限与尖点](papers/06-pairing.md#limit)**

H01 的共存尺寸上，两种非零响应均有正的每电子下界。取相同的磁长归一化，球面与固定形状环面在填充 2/D 的每电子基态能量极限相同。H(2/3)+gA 在 g = 0 的右导数为零，左导数严格为正。

### H06

**[Full zero set of the bulk energy density](papers/06-pairing.en.md#locus)**

For even p ≥ 2 at filling 2/(2p+1), fix a nonzero six-body direction (x,y,z) and the lower contacts. The ground-state energy per electron on a sphere or fixed-shape torus tends to zero exactly when z(x−3y/2)(xz−y²) = 0.

**[体能量密度的完整零点集合](papers/06-pairing.md#locus)**

正偶数 p，填充 2/(2p+1)，固定非零六体方向 (x,y,z) 及低体接触项。球面与固定形状环面的每电子基态能量趋于零当且仅当 z(x−3y/2)(xz−y²) = 0。

## IX · Gap closure at two endpoints of a six-body Jain family · 两层 Jain 插值中两个六体端点的闭隙

### J01

**[Gap closure at the pairing endpoint](papers/07-gap.en.md#gap)** · [Proof](papers/07-gap.en.md#local)

Fix even p ≥ 2 and D = 2p+1. At the pairing endpoint H(∞), the first positive energy is at most C(log N)²/N for all sufficiently large even N on a sphere at N<sub>φ</sub> = DN/2−p−2 and on a fixed-shape torus at N<sub>φ</sub> = DN/2. The bound also holds at total angular momentum zero for spherical N = 4k+2. Contact strengths are fixed in magnetic-length units.

**[配对端点的闭隙](papers/07-gap.md#gap)** · [证明](papers/07-gap.md#local)

固定正偶数 p，D = 2p+1，六体接触取配对端点 H(∞)。球面 N<sub>φ</sub> = DN/2−p−2、固定形状环面 N<sub>φ</sub> = DN/2，所有充分大偶数 N 的第一正能量至多为 C(log N)²/N。球面 N = 4k+2 在总角动量零扇区也成立。接触强度固定在磁长单位。

### J02

**[Torus gap closure at the zero-parameter six-body endpoint](papers/07-gap.en.md#zero)** · [Proof](papers/07-gap.en.md#triple)

Fix even p ≥ 2 and D = 2p+1 on a fixed-shape torus with N<sub>φ</sub> = DN/2. At fixed contact strengths in magnetic-length units, the first positive energy of the six-body H(0) above all 3D zero modes is at most C(log N)²/N for all sufficiently large even N. The gaps at the three-body Gaffnian and physical Jain points remain open.

**[六体零参数端点的环面闭隙](papers/07-gap.md#zero)** · [证明](papers/07-gap.md#triple)

固定正偶数 p，D = 2p+1，固定形状环面 N<sub>φ</sub> = DN/2。固定磁长单位下的接触强度，六体 H(0) 在全部 3D 个零模后的第一正能量对所有充分大偶数 N 至多为 C(log N)²/N。三体 Gaffnian 和物理 Jain 点的能隙仍未确定。

## X · Orbital entanglement counting and minimum interaction order for Laughlin states · Laughlin 态的轨道纠缠计数与最低相互作用体数

### E01

**[Finite orbital counting bound](papers/08-laughlin-oes.en.md#bound)**

For every integer m ≥ 1, one orbital cut of a spherical Laughlin state at ν = 1/m gives at most the smaller of the two partition counts in each particle-number and angular-momentum block.

**[有限轨道计数上界](papers/08-laughlin-oes.md#bound)**

球面 Laughlin 态 ν = 1/m，m 为任意正整数。按轨道顺序切一刀，每个粒子数和角动量分块的非零奇异值个数至多为两侧分拆数的较小值。

[Lean 4 · E01](lean/COVERAGE.md#e01)

### E02

**[Exact counting at bosonic 1/2](papers/08-laughlin-oes.en.md#bosons)**

Every block attains the bound at every finite size and single orbital cut. Transposing the partitions on one side produces a positive definite Gram minor.

**[玻色 1/2 的等号](papers/08-laughlin-oes.md#bosons)**

任意有限尺寸、任意单次轨道切割、全部分块都达到上界。转置一侧分拆后，得到正定 Gram 子矩阵。

[Lean 4 · E02](lean/COVERAGE.md#e02)

### E03

**[Exact counting at fermionic 1/3](papers/08-laughlin-oes.en.md#fermions)**

Every block attains the bound for any finite size and single orbital cut. For transposed rectangles a quotient-ring recursion forces total rank C(a+b,a), saturating every block separately.

**[费米 1/3 的等号](papers/08-laughlin-oes.md#fermions)**

任意有限尺寸的每个单次轨道切割都逐块达到上界。两矩形互为转置时，商环递推给出总秩 C(a+b,a)，结合逐块上界即得结论。

[Lean 4 · E03](lean/COVERAGE.md#e03)

### E04

**[Polar orbital ranks at odd Laughlin denominators](papers/08-laughlin-oes.en.md#oddranks)**

For spherical fermionic Laughlin states at ν = 1/m with m = 2r−1 ≥ 3, retain 2 ≤ ℓ ≤ N−1 consecutive polar orbitals. The a-particle block at orbital sum m·a(a−1)/2 + d has rank equal to the number of partitions of d in a rectangle with a rows and ℓ−1−r(a−1) columns. Negative width gives rank zero. The vacuum has rank one.

**[奇分母 Laughlin 态的极区轨道纠缠秩](papers/08-laughlin-oes.md#oddranks)**

球面费米 Laughlin 态 ν = 1/m，m = 2r−1 ≥ 3，保留 2 ≤ ℓ ≤ N−1 个连续极区轨道。a 粒子块在轨道指标和 m·a(a−1)/2 + d 的秩，等于 a 行、ℓ−1−r(a−1) 列矩形内大小为 d 的分拆数。负宽度给零秩，真空块秩一。

[Lean 4 · E04](lean/COVERAGE.md#e04)

### E05

**[Minimum interaction order for the orbital support](papers/08-laughlin-oes.en.md#oddorder)**

In E04, use one positive semidefinite number-conserving Hamiltonian with the Schmidt support as its kernel in every particle sector. Set q = ⌈ℓ/r⌉ and δ = ℓ−1−r(q−1). The minimum order is r for q ≥ r and q plus the indicator of δ ≥ q for q < r. For ℓ ≥ r(r−1) exactly ℓ−r(r−1)+1 independent new r-body annihilation conditions are required. Explicit pair and triple operators are given at 1/5.

**[选出轨道纠缠支撑的最低相互作用体数](papers/08-laughlin-oes.md#oddorder)**

在 E04 的范围内，用同一守粒子数正半定哈密顿量在所有粒子数上以 Schmidt 支撑为核。取 q = ⌈ℓ/r⌉，δ = ℓ−1−r(q−1)。最低体数在 q ≥ r 时为 r，在 q < r 时为 q 加上 δ ≥ q 的指示数。若 ℓ ≥ r(r−1)，恰需 ℓ−r(r−1)+1 个独立的新 r 体湮灭条件。给出 1/5 的显式二体及三体算符。

[Lean 4 · E05](lean/COVERAGE.md#e05)

## XI · Local Parent Hamiltonians and Composite-Fermion Excitations of Jain–Kamilla and Hard-Core Projected States · 两层 Jain 态的投影、局域母哈密顿量与复合费米子激发

### JK01

**[From JK to one-factor hard-core projection](papers/jk-two.en.md#microscopic)** · [Proof](papers/jk-two.en.md#projectionproof)

For two filled levels on the sphere, take N=2n≥6 and positive even p, with limiting filling 2/(2p+1). Let Φ₂ denote the filled determinant and Δ the Vandermonde factor. For positive integer q, project Φ₂Δ<sup>q</sup> to the lowest Landau level at flux q(N−1)+n−2, then multiply by Δ<sup>p−q</sup>. Division is exact for q&gt;p. With t=3+1/q, the fixed-N limit q→∞ gives JK, q=p gives full projection, and q=1 gives one-factor hard-core projection (HC). HC retains nonzero pair weight at M=p−1.

**[从 JK 到单幂硬核投影](papers/jk-two.md#microscopic)** · [证明](papers/jk-two.md#projectionproof)

球面两层闭壳 N=2n≥6，p 为正偶数，极限填充率 2/(2p+1)。令 Φ₂ 为满两层行列式，Δ 为一份差积。对正整数 q，把 Φ₂Δ<sup>q</sup> 投影到磁通 q(N−1)+n−2 的最低朗道能级，再乘 Δ<sup>p−q</sup>。q&gt;p 时整除。写 t=3+1/q，固定 N 取 q→∞ 得 JK，q=p 得完全投影，q=1 得单幂硬核投影（HC）。HC 在二体 M=p−1 有非零权重。

[Derivation and certificates · 技术附录](supplement/README.md#jk01)

[Lean 4 · JK01](lean/COVERAGE.md#jk01)

### JK02

**[Selecting each point by varying one six-body multiplet](papers/jk-two.en.md#parent)** · [Proof](papers/jk-two.en.md#parentproof)

At N<sub>φ</sub>=p(N−1)+n−2 under JK01, the two- through five-body constraints leave ⌊(n+1)/2⌋ singlets. Varying one penalized multiplicity direction, with its entire magnetic multiplet at six-particle M=15p+3, gives a unique densest zero mode at every 3≤t≤4. The spherical inner product and highest-weight projection fix the direction.

**[逐点改变一个六体多重态选出曲线上各态](papers/jk-two.md#parent)** · [证明](papers/jk-two.md#parentproof)

JK01 所述两层球面闭壳取 N<sub>φ</sub>=p(N−1)+n−2。二至五体约束共同留下 ⌊(n+1)/2⌋ 个单态。改变六体 M=15p+3 内一个完整多重态的受罚方向，对每个 3≤t≤4 都有唯一最密零模。该方向由球面物理内积及最高权投影确定。

[Derivation and certificates · 技术附录](supplement/README.md#jk02)

[Lean 4 · JK02](lean/COVERAGE.md#jk02)

### JK03

**[Common support and minimal body order](papers/jk-two.en.md#support)** · [Proof](papers/jk-two.en.md#supportproof)

Fix positive even p. JK and full projection have identical support in each fixed two- through five-body short-range window on sufficiently large two-level shells. With fixed body order, a uniform finite cutoff and a common rotational scalar per group size, nondegenerate selection of either state on an unbounded shell sequence requires and admits order six and cutoff 15p+3, even with signed terms. At 2/5 the penalty directions within the low-body allowed space approach an angle of 2.096544° in the plane. The lower bound on interaction order here concerns JK and full projection only.

**[支撑相同的范围与六体最小性](papers/jk-two.md#support)** · [证明](papers/jk-two.md#supportproof)

固定正偶 p。充分大的两层球面闭壳上，JK 与完全投影在二至五体任一固定短程窗口中支撑相同。在固定最高体数、统一有限截止且同体数各组作用同一旋转标量的模型中，沿无界闭壳序列非简并选出任一态最少需要六体、截止 15p+3，允许正负相消。2/5 的两条受罚方向在低体允许空间中的平面极限夹角约 2.096544°。最小体数下界未推广到 HC。

[Derivation and certificates · 技术附录](supplement/README.md#jk03)

### JK04

**[Minimum number of directions preserving every zero mode](papers/jk-two.en.md#reduction)** · [Proof](papers/jk-two.en.md#reductionproof)

At fixed t in JK02, use the same rotationally invariant list across particle numbers at each flux. To reproduce the kernel at all fluxes and particle numbers after removing the constant term, the smallest uniform bound on the sum of multiplicity-block ranks is p/2+3. At 2/5 one specified direction at each of (3,3), (4,10), (5,20) and (6,33) suffices. This fixes the kernel without specifying the positive spectrum.

**[保持全部零模的最少赝势方向](papers/jk-two.md#reduction)** · [证明](papers/jk-two.md#reductionproof)

对 JK02 的 3≤t≤4 模型，要求每个磁通下各粒子数共用旋转标量清单并在全部磁通和人数上等核。扣除常数项后，以各重数块秩之和计，最小统一上限为 p/2+3。2/5 仅需 (k,M)=(3,3)、(4,10)、(5,20)、(6,33) 各一条指定方向。相同的零模空间不固定正能谱。

[Derivation and certificates · 技术附录](supplement/README.md#jk04)

[Lean 4 · JK04](lean/COVERAGE.md#jk04)

### JK05

**[Local energy cost and exponential orthogonality](papers/jk-two.en.md#orthogonality)** · [Proof](papers/jk-two.en.md#energyproof)

Fix positive even p and positive lower-body couplings. Use either the specified fixed Taylor strengths or a full multiplet projector with fixed positive coupling per unordered sextet. For all large shells and s,t∈[3,4], the energy per electron of state t in model s is bounded above and below by positive multiples of (s−t)². The probability of measuring the six-body term at most aN(s−t)² is at most exp[−bN(s−t)²]. The normalized overlap amplitude is at most exp[−cN(s−t)²]. The positive constants a,b,c are independent of N,s,t. No uniform gap is assumed.

**[局域能量代价与指数正交](papers/jk-two.md#orthogonality)** · [证明](papers/jk-two.md#energyproof)

固定正偶 p 和低体正耦合，采用文中固定的 Taylor 强度或每个无序六人组固定正耦合的完整多重态投影。充分大闭壳上，s,t∈[3,4] 时，态 t 在模型 s 中的每电子能量与 (s−t)² 双向可比。测量六体项得到不超过 aN(s−t)² 的概率至多 exp[−bN(s−t)²]，两归一化态的重叠振幅至多 exp[−cN(s−t)²]。a,b,c 为独立于 N,s,t 的正常数。证明无需一致能隙。

[Derivation and certificates · 技术附录](supplement/README.md#jk05)

### JK06

**[An exact exponential of double CF excitations](papers/jk-two.en.md#pairs)** · [Proof](papers/jk-two.en.md#pairproof)

For the closed shells of JK01 with n≥p/2+2 a pure double excitation T₂ gives Y(t) ∝ 𝒥 exp[(t−3)T₂] Φ₂, with 𝒥 the JK map. For open shells fix N, p=2r and effective flux d with N≥6, N≤2d+4 and r≤d≤r(N−2)−3. A single T₂ realizes full projection for all inputs in the two lowest levels. Set γ<sub>q</sub>=(d+2)q/[q(N−1)+d+2]. Rescale each component of Λ₁ occupation j by (γ<sub>p</sub>/γ<sub>r</sub>)<sup>j</sup>, then apply exp(T₂/p) followed by the JK map.

**[双 CF 激发的精确指数表示](papers/jk-two.md#pairs)** · [证明](papers/jk-two.md#pairproof)

在 JK01 的闭壳上，若 n≥p/2+2，一个纯双激发算符 T₂ 给出 Y(t) ∝ 𝒥 exp[(t−3)T₂] Φ₂，其中 𝒥 为 JK 映射。开壳时固定 N、p=2r 和有效磁通 d，要求 N≥6、N≤2d+4、r≤d≤r(N−2)−3。所有低两层输入可共用一个 T₂ 来实现完全投影。令 γ<sub>q</sub>=(d+2)q/[q(N−1)+d+2]。先按 Λ₁ 占据数 j 乘以 (γ<sub>p</sub>/γ<sub>r</sub>)<sup>j</sup>，再依次施加 exp(T₂/p) 和 JK 映射。

[Derivation and certificates · 技术附录](supplement/README.md#jk06)

### JK07

**[CF promotions required across projections](papers/jk-two.en.md#cost)** · [Proof](papers/jk-two.en.md#costproof)

On two-level closed shells with N≥6 and fixed positive even p, exact JK expansions of the fully projected or HC state require a minimum of 2⌊(N−2)/4⌋ simultaneous promotions. The least total level-jump cutoff is Θ(N²). Between JK and full projection, keep one filled-shell vacuum fixed and approximate it by arbitrary linear combinations of configurations projected with the other prescription. A fixed overlap amplitude threshold 0&lt;ε≤1 requires Θ(N) simultaneous promotions in either direction.

**[跨投影展开需要提升的 CF 人数](papers/jk-two.md#cost)** · [证明](papers/jk-two.md#costproof)

两层闭壳固定正偶 p，N≥6。用 JK 构型精确展开完全投影或 HC 态，最少须允许 2⌊(N−2)/4⌋ 人同时升层，总升层数最小截止为 Θ(N²)。在 JK 与完全投影之间，固定一端为满壳真空，另一端允许投影构型的任意线性组合。达到固定重叠振幅下限 0&lt;ε≤1 的同时升层人数截止在两个方向均为 Θ(N)。

[Derivation and certificates · 技术附录](supplement/README.md#jk07)

### JK08

**[JK excitons required for an electronic density wave](papers/jk-two.en.md#density)** · [Proof](papers/jk-two.en.md#densityproof)

On 2/5 JK spherical closed shells with N≥10, a nonzero Girvin–MacDonald–Platzman density wave needs exactly two JK excitons at L=2 and three at 3≤L≤N<sub>φ</sub>. For N≥6, superpositions within the bands of one and two extra defects can give the same electronic single-exciton quadrupole ray. In each magnetic component of the single-exciton quadrupole space the compressed three-body M=3 contact has rank one, and the full four-body M=10 contact is strictly positive on its one-dimensional kernel.

**[电子密度波所需的 JK 激子数](papers/jk-two.md#density)** · [证明](papers/jk-two.md#densityproof)

球面 2/5 JK 闭壳 N≥10，非零 Girvin–MacDonald–Platzman 密度波的精确表示在 L=2 最少需要两个 JK 激子，在 3≤L≤N<sub>φ</sub> 最少需要三个。对 N≥6，允许带内叠加时，缺陷增量 1 和 2 可给出相同的四极单激子电子射线。四极单激子空间内每个磁分量的三体 M=3 接触项秩一，完整四体 M=10 接触项在其一维核上严格为正。

[Derivation and certificates · 技术附录](supplement/README.md#jk08)

## XII · Projection Rules and Local Parent Hamiltonians for Higher-Level Jain States · 高层 Jain 态的投影与局域母哈密顿量

### JK12

**[Isolated projections and continuous paths at 3/7](papers/jk-higher.en.md#vortexrules)** · [Proof](papers/jk-higher.en.md#paths)

On 3/7 spherical closed shells take N=3n≥9 and N<sub>φ</sub>=7n−5. In the normalized continuation with the same shared and private powers for every pair, exactly three finite complex parameter choices are pole-free. They give JK, full projection and one-factor HC. Independent displacements of the two vortices allow a real-analytic path through all three states that leaves their span. Truncating each electron’s intermediate Landau levels at the first excited level yields a fourth independent state.

**[3/7 的离散投影与连续路径](papers/jk-higher.md#vortexrules)** · [证明](papers/jk-higher.md#paths)

球面 3/7 闭壳 N=3n≥9，N<sub>φ</sub>=7n−5。限定每对电子的共享幂、私有幂相同，采用文中的归一延拓。有限复参数中恰有 JK、完全投影和单幂 HC 三个无极点解。允许两份涡旋独立位移后，一条实解析路径穿过三态，中间会离开三态的线性张成空间。逐电子把中间朗道能级截到第一激发级还给出线性独立的第四态。

[Derivation and certificates · 技术附录](supplement/README.md#jk12)

### JK13

**[A common three-state kernel and one-channel selection at 3/7](papers/jk-higher.en.md#commonspan)** · [Proof](papers/jk-higher.en.md#threebranches)

On the sphere at 3/7, positive terms through order nineteen with cutoff 374 have the three-state span as their densest kernel. A single six-body M=26 direction selects any one state for N≥12. The first shell uses a five-body M=18 direction. On sufficiently large shells, positive local terms of fixed finite order and cutoff annihilating a superposition annihilate each participating branch.

**[3/7 三态共同核与单方向选态](papers/jk-higher.md#commonspan)** · [证明](papers/jk-higher.md#threebranches)

球面 3/7 有最高十九体、截止 374 的逐组正项模型，最密核恰为三态张成。N≥12 时用一条六体 M=26 方向任选其一，首个闭壳用五体 M=18。充分大壳上，固定有限体数和截止的逐组正项若湮灭三态的叠加，就分别湮灭每个参与分支。

[Derivation and certificates · 技术附录](supplement/README.md#jk13)

### JK14

**[Minimum order ten for JK at 3/7](papers/jk-higher.en.md#minimumorder)** · [Proof](papers/jk-higher.en.md#tenbody)

On the 3/7 sphere let N=3n. Use the same positive semidefinite rotational scalar for all groups of a given size and fixed finite cutoffs for each size. Selecting JK as the unique densest zero mode on every sufficiently large shell requires order ten. The specified nine-body terms through M=76 and one ten-body M=93 direction suffice. Any model of order at most nine that keeps JK at zero energy retains another singlet on infinitely many shells. For a separate, specified nine-body model through M=77 with n≥50, the nullity is two if n is 1 modulo 3 and one otherwise.

**[3/7 JK 的十体最小性](papers/jk-higher.md#minimumorder)** · [证明](papers/jk-higher.md#tenbody)

球面 3/7 闭壳 N=3n。同体数各组取相同的旋转不变半正定项，各体的相对角动量截止固定有限。要在每个充分大闭壳唯一最密地选出 JK，最低需要十体。九体 M≤76 的指定约束加一条十体 M=93 方向足够。只用九体及以下且保持 JK 零能的模型在无穷多个闭壳上都保留另一条单态。对文中另一个指定的纯九体 M≤77 模型，n≥50 时，n 除以 3 余 1 则有两个零模，其余只有一个。

[Derivation and certificates · 技术附录](supplement/README.md#jk14)

### JK15

**[Switching two projections at 3/7 with ten-body terms](papers/jk-higher.en.md#endpointswitch)** · [Proof](papers/jk-higher.en.md#tenbody)

For N=3n≥12 on the 3/7 sphere, adding one full ten-body M=95 multiplet projector per endpoint to the specified common terms of orders four through ten selects JK and full projection, respectively, as unique densest zero modes. Take identical positive semidefinite rotational scalars for groups of each size, fixed finite cutoffs, total interaction order at most ten and ten-body cutoff at most 95. If adding one direction per endpoint in the same sector to a common interaction must give unique zero modes on all sufficiently large shells, that sector must be ten-body M=95. The six-body M=26 support lines approach an angle of 1.999523°. The angle alone gives neither a positive lower bound on cross energy per particle nor an exponential overlap bound.

**[3/7 两种投影的十体切换](papers/jk-higher.md#endpointswitch)** · [证明](papers/jk-higher.md#tenbody)

球面 3/7 闭壳 N=3n≥12。在指定的四至十体共同项上，两端各加一条十体 M=95 的完整多重态投影，分别唯一最密地选出 JK 和完全投影。若同体数各组取相同的旋转不变半正定项、各体截止固定有限、共同项与选态项合计最高十体且十体截止不超过 95，要求在所有充分大闭壳上给两端各加同一档的一条方向并分别得到唯一零模，则只能选十体 M=95 档。两态的六体 M=26 支撑线夹角趋于约 1.999523°。夹角本身不能推出正的交叉能量密度下界或指数正交。

[Derivation and certificates · 技术附录](supplement/README.md#jk15)

### JK16

**[Continuous parents of order at most nine at 3/13](papers/jk-higher.en.md#continuouscontrol)** · [Proof](papers/jk-higher.en.md#arcparents)

On 3/13 shells with N=3n≥9 the uniform-power extension has a regular two-dimensional image. Along two specified arcs joining full projection and JK, continuous parents of order at most nine have a unique densest zero mode. The stated six-body M=56 amplitude ratio divided by −12 increases strictly from 17/13 to 8/5 along each arc separately. One-factor HC lies off the arcs and has a separate unique-zero-mode construction through order ten. The infinite shared-power limit differs from JK.

**[3/13 的连续九体母模型](papers/jk-higher.md#continuouscontrol)** · [证明](papers/jk-higher.md#arcparents)

球面 3/13 闭壳 N=3n≥9。统一幂延拓给出二维正则射影像。连接完全投影和 JK 的两条指定弧上存在连续的至多九体唯一最密母模型，文中六体 M=56 振幅比除以 −12 后沿每条弧分别从 17/13 严格增至 8/5。弧外单幂 HC 另有至多十体的唯一零模构造。纯共享幂趋于无穷不再得到 JK。

[Derivation and certificates · 技术附录](supplement/README.md#jk16)

### JK17

**[Filled levels and the dimension of the projection family](papers/jk-higher.en.md#regularity)** · [Proof](papers/jk-higher.en.md#polecriterion)

On the sphere at ν=ℓ/(ℓp+1), fix ℓ≥3 and positive even p. Within the stated real extension of uniform shared and private powers, sufficiently large shells admit finitely many candidates for regular rays when p&lt;2(ℓ−1), and a two-dimensional image when p≥2(ℓ−1). For ℓ=4, p=2 and p=4 give exactly three and eight regular rays, respectively.

**[满层数与投影族的维数](papers/jk-higher.md#regularity)** · [证明](papers/jk-higher.md#polecriterion)

球面 ν=ℓ/(ℓp+1)，固定 ℓ≥3 与正偶 p。限于统一共享幂与私有幂的指定实延拓，在充分大闭壳上，p&lt;2(ℓ−1) 时无极点非零态只有有限个候选，p≥2(ℓ−1) 时射影像为二维。ℓ=4 时，p=2、4 分别恰有三、八条正则射线。

[Derivation and certificates · 技术附录](supplement/README.md#jk17)

### JK18

**[Exponentially many competing zero modes at 4/9](papers/jk-higher.en.md#fourlevels)** · [Proof](papers/jk-higher.en.md#nonagon)

On sufficiently large 4/9 shells, consider identical positive rotational scalars at each order, arbitrary fixed finite cutoffs through order eight, nine-body terms only through M=71 and no higher terms. Keeping JK at zero energy leaves exponentially many zero modes. One nine-body M=72 direction removes the explicit competitor family in the proof. Whether order nine suffices for uniqueness remains open.

**[4/9 的指数多竞争零模](papers/jk-higher.md#fourlevels)** · [证明](papers/jk-higher.md#nonagon)

球面 4/9 的充分大闭壳上，若相同体数各组用相同旋转正项，八体及以下截止任意固定有限，九体仅取 M≤71，且无更高体项，保留 JK 零能就留下指数多零模。一条九体 M=72 方向可以排除证明所构造的竞争族。九体能否单独选出唯一 JK 零模仍未确定。

[Derivation and certificates · 技术附录](supplement/README.md#jk18)
