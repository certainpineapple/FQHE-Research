# Results · 成果索引

[Overview · 总览](README.md) · [Verification · 复算](VERIFICATION.md) · [Lean](lean/COVERAGE.md)

54 indexed statements in eight papers. Each ID follows the result across revisions. The two titles link to the corresponding derivations.

八篇稿件按物理问题组织，共 54 项。编号跟随结论，点击中英文标题可跳至相应论证。有限体系的计算不能替代一般命题。

## I · Local parent Hamiltonian for fully projected Jain states · 完全投影 Jain 态的局域母哈密顿量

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

Fix an integer p ≥ 1 and a relative angular momentum cutoff T. On every sufficiently large closed shell, any rotationally invariant interaction of order at most five having the projected Jain state as an eigenstate gives the same energy to all ⌊(N+2)/4⌋ singlets of A02. The coefficients may have either sign and vary independently with size. With a common cutoff, six bodies suffice to make the target a nondegenerate eigenstate for T ≥ 15p+3. Below that value no body order suffices.

**[固定截断下六体最小性](papers/01-jain.md#minimality)**

固定正整数 p 和相对角动量上限 T。对每个充分大的闭壳层，若旋转不变、最高五体的相互作用以投影 Jain 态为本征态，同能空间必包含 A02 的全部 ⌊(N+2)/4⌋ 个单态。允许正负抵消和逐尺寸选取系数。各体数共同截断时，T ≥ 15p+3 时用六体即可使目标态成为非简并本征态。低于该值时任何体数都不够。

### A06

**[Minimum equal-kernel list](papers/01-jain.en.md#reduction)**

At every flux the pair exclusions and one multiplet each at 3p−3, 6p−2, 10p and 15p+3 give the same kernel. Matching all kernels from two through six particles at one N<sub>φ</sub> ≥ 5p+1 requires exactly ⌊(p−1)/2⌋+4 positive multiplet projectors. Section 14 gives separate hypotheses for uniqueness on closed shells alone.

**[等核模型的最少项数](papers/01-jain.md#reduction)**

保留原二体排斥及三至六体在 3p−3、6p−2、10p、15p+3 各一个多重态，任意磁通等核。在同一 N<sub>φ</sub> ≥ 5p+1 同时匹配二至六粒子的核，最少需 ⌊(p−1)/2⌋+4 个正投影多重态。只要求闭壳唯一时，另见第 14 节的条件。

### A07

**[Explicit local contact operators](papers/01-jain.en.md#contact)**

For every integer p ≥ 1, contact derivatives reproduce the reduced operator on the full LLL. Retain the pair terms and use orders 3p−3, 6p−2, 10p, 15p+3. The full and reduced models can have different positive spectra.

**[显式局域接触算符](papers/01-jain.md#contact)**

对每个正整数 p，接触导数在整个最低朗道能级逐项还原精简算符。保留二体项，另用 3p−3、6p−2、10p、15p+3 阶导数。完整模型与精简模型的非零谱可以不同。

### A08

**[Singlets squeezed from the Jain root](papers/01-jain.en.md#squeezing)**

On every closed shell the singlets dominated by the Jain root form exactly the clustering kernel of A02. At p = 2 this proves the 2009 counting conjecture of Regnault, Bernevig and Haldane. Graph polynomials indexed by the maximum number of pairs give an independent proof and an explicit basis.

**[Jain 根构型下的受挤压单态](papers/01-jain.md#squeezing)**

任意闭壳层上，Jain 根支配的旋转单态空间恰等于 A02 的聚类核。取 p = 2 即证 Regnault、Bernevig 与 Haldane 的 2009 年计数猜想。按最多配对数构造的图多项式给出独立证明及一组显式基。

### A09

**[Rotational averaging at fixed total degree](papers/01-jain.en.md#rotation)**

One test collects all coefficients at the chosen degree and can penalize many multiplets. At closure N = 2n, n ≥ 3, the rotational average at six-body degree 15p+3 has the kernel of A01. Use four bodies at degree 6p for n = 2. With h extra flux units, n ≥ 4+5h suffices. At p = 2, n = 3, h = 1 the dimensions are 36 and 28.

**[固定总次数的旋转平均](papers/01-jain.md#rotation)**

固定总次数的检验收集该次数的全部系数，可排斥多个多重态。闭壳 N = 2n、n ≥ 3 时，六体次数 15p+3 的旋转平均与 A01 等核。n = 2 用四体次数 6p。多加 h 个磁通时，n ≥ 4+5h 足够。p = 2、n = 3、h = 1 时两核维数为 36 和 28。

### A10

**[Six-body minimality for growing cutoffs](papers/01-jain.en.md#growing)**

Fix even p ≥ 2 on a sphere. For rotational scalars of orders two through five with limsup T<sub>N</sub>/N < 1/2 in relative angular momentum, eigenstate status of the projected closed shell forces degeneracy with the full lower-body clustering kernel at large size. Signed size-dependent terms are allowed.

**[增长截断下的六体最小性](papers/01-jain.md#growing)**

球面正偶数 p 固定。二至五体旋转标量的相对角动量截断满足 limsup T<sub>N</sub>/N < 1/2 时，即使允许正负项随尺寸变化，只要闭壳投影 Jain 态是本征态，充分大时整个低体聚类核都与它同能。

## II · Composite fermions in the extra quasihole zero modes · 额外准空穴零模的复合费米子构型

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

### B03

**[Complete single-hole kernel](papers/02-charged.en.md#singlehole)**

For N = 2n+1, N<sub>φ</sub> = (2p+1)n−1 and n ≥ 4 the local kernel has 3n states. The upper-level hole, lower-level hole and hole dressed by a collective exciton contribute one angular momentum multiplet each, with n+2, n and n−2 states.

**[单准空穴的全部零模](papers/02-charged.md#singlehole)**

N = 2n+1、N<sub>φ</sub> = (2p+1)n−1、n ≥ 4 时，局域核恰有 3n 个态。上层空穴、下层空穴、带集体激子的空穴依次给 n+2、n、n−2 个态，各为一个角动量多重态。

### B04

**[No single-quasiparticle zero mode](papers/02-charged.en.md#singleparticle)**

For N = 2n+1, N<sub>φ</sub> = (2p+1)n−2 and n ≥ 2 the local parent has trivial kernel. The lowest CF occupation (n−1,n+1,1) retains all n+3 states at L = (n+2)/2. This gives no energy ordering.

**[单准粒子扇区无零模](papers/02-charged.md#singleparticle)**

N = 2n+1、N<sub>φ</sub> = (2p+1)n−2、n ≥ 2 时局域母模型无零模。最低 CF 构型 (n−1,n+1,1) 投影后保留 L = (n+2)/2 的 n+3 个态。能谱排序待定。

### B05

**[Two extra exciton branches](papers/02-charged.en.md#excitons)**

At N = 2n ≥ 8, N<sub>φ</sub> = p(2n−1)+n−1, coherent promotion from the second to the third CF level gives two extra zero-mode multiplets, L = n−2 and n−3, of total dimension 4n−8 modulo the full two-level image.

**[两条额外激子支](papers/02-charged.md#excitons)**

N = 2n ≥ 8、N<sub>φ</sub> = p(2n−1)+n−1 时，从第二层向第三层做相干提升，在完整两层 CF 像之外得到 L = n−2 和 n−3 两支零模，共 4n−8 个独立方向。

### B06

**[Exact counts at small sizes](papers/02-charged.en.md#smallshells)**

For every p the N = 7 single hole has ten zero modes. Of the 60 states at N = 8 with two holes, the two-level occupations give 15+24+6 = 45, starting with 15 in the lowest branch. The remaining 15 form 2V₂ ⊕ V₁ ⊕ 2V₀.

**[小尺寸的逐自旋计数](papers/02-charged.md#smallshells)**

对每个 p，N = 7 的单空穴有 10 个零模。N = 8 的双空穴有 60 个零模，其中两层构型给 15+24+6 = 45 个，最低分支占前 15 个。两层像外另有 2V₂ ⊕ V₁ ⊕ 2V₀。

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

### G02

**[Third branch of a free torus quasihole](papers/02-charged.en.md#freetorushole)**

For even p ≥ 2, N = 2n+1 ≥ 9 and N<sub>φ</sub> = pN+n+1 at any shape and common electronic twist, the projected two-level image has dimension 2N<sub>φ</sub> and the unpinned local kernel has dimension 3N<sub>φ</sub>. Include all compatible internal twists and overall magnetic translations.

**[环面自由单空穴的第三支](papers/02-charged.md#freetorushole)**

正偶数 p，N = 2n+1 ≥ 9，N<sub>φ</sub> = pN+n+1。任意形状及共同电子扭转下，两层投影像有 2N<sub>φ</sub> 维，未钉扎局域核有 3N<sub>φ</sub> 维。允许所有相容的内部扭转与整体磁平移。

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

### C02

**[Degeneracy with signed terms](papers/02-charged.en.md#locality)**

Assume rotation invariance and fixed body and relative angular momentum cutoffs. Up to scalars, each local matrix entry in fixed highest-weight bases follows one algebraic branch in flux with no separate N dependence. If all large closed shells are eigenstates, at large n at least 3n one-hole and (9n²−11n+8)/2 two-hole states share the respective energies, which need not be minimal.

**[允许正负抵消时的简并](papers/02-charged.md#locality)**

旋转不变，体数与相对角动量截断固定。除标量外，每个局域矩阵元在固定最高权基下沿同一磁通代数函数分支，不另依赖 N。若所有充分大的闭壳态都是本征态，则充分大时单、双空穴各至少有 3n、(9n²−11n+8)/2 个态同能。此能量未必最低。

## III · Locality and the cost of selecting a projected space · 完全投影后的局域性与选态代价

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

### D02

**[Exact kernel after elimination](papers/03-schur.en.md#kernel)**

For N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−p(N−1) ≥ 0, ker S equals the full projected two-level CF space, of dimension C(2N<sub>φ</sub><sup>∗</sup>+4,N) if N ≥ N<sub>φ</sub><sup>∗</sup>+4. For n ≥ 2 there is a unique closed shell, both hole branches with (n+2)+n states and no single-quasiparticle zero mode.

**[消元后的精确零模](papers/03-schur.md#kernel)**

有效磁通 N<sub>φ</sub><sup>∗</sup> = N<sub>φ</sub>−p(N−1) ≥ 0 时，ker S 是整个两层 CF 投影像。N ≥ N<sub>φ</sub><sup>∗</sup>+4 时维数为 C(2N<sub>φ</sub><sup>∗</sup>+4,N)。n ≥ 2 时闭壳唯一，单空穴保留两支共 (n+2)+n 个态，单准粒子无零模。

### D03

**[Nonadditivity at infinite separation](papers/03-schur.en.md#sphere)**

At fixed particle number five, normalizing the planar pair pseudopotential V<sub>p−1</sub> to one, the mixed energy difference at opposite poles tends to δₚ > 0. At p = 2 it is 54130344250743 / 935358180945625. This is not a bulk gap.

**[无限远仍有能量差](papers/03-schur.md#sphere)**

固定五个粒子，按平面极限下二体赝势 V<sub>p−1</sub> = 1 定标，球面两极的混合能量差趋于 δₚ > 0。p = 2 的精确值为 54130344250743 / 935358180945625。此极限不测量热力学能隙。

### D04

**[Long-range four- and five-body widths](papers/03-schur.en.md#plane)**

The connected planar five-body spectral width has limit inferior at least δₚ > 0. For p ≥ 3 the four-body widths also have strictly positive limit inferior. At p = 2 the five-body width exceeds 0.05787 for every m ≥ 200.

**[四体和五体的长程谱宽](papers/03-schur.md#plane)**

平面不可约五体块谱宽的下极限至少为 δₚ > 0。p ≥ 3 时不可约四体的谱宽下极限也严格为正。p = 2 的五体谱宽在所有 m ≥ 200 大于 0.05787。

### D05

**[First persistent spectral width](papers/03-schur.en.md#threshold)**

The connected three-body term vanishes at m ≥ 3p+8. Four-body terms decay exponentially at p = 1, 2. The first persistent width after static elimination occurs at order five for p = 1, 2 and at order four for p ≥ 3.

**[首次不衰减的体数](papers/03-schur.md#threshold)**

三体不可约项在 m ≥ 3p+8 恒为零。p = 1、2 时四体项指数衰减。故静态消元后谱宽不衰减的最低体数在 p = 1、2 时为五，p ≥ 3 时为四。

### D06

**[Even and odd four-body limits](papers/03-schur.en.md#widths)**

For the contacts (D.2) at every p ≥ 3, finite pair matrices determine both limits. At fermionic 2/9 the four-body spectral width tends to 19684/39429 for even m and 5453/217646 for odd m.

**[四体谱宽的两个极限](papers/03-schur.md#widths)**

对式 (D.2) 和每个 p ≥ 3，两个极限都由有限对矩阵给出。在费米 2/9，偶数 m 的四体谱宽趋于 19684/39429，奇数 m 时趋于 5453/217646。

### D07

**[Finite thresholds for width bounds](papers/03-schur.en.md#envelopes)**

The bounds in (D.47) give computable sufficient thresholds for the widths to exceed half the respective cluster differences. They apply to five bodies for p ≥ 1 and four for p ≥ 3. At 2/9 these are m = 130 for four bodies and m = 253 for five. The thresholds need not be optimal.

**[谱宽正下界的有限起点](papers/03-schur.md#envelopes)**

式 (D.47) 给出谱宽超过对应分簇能量差一半的充分阈值。五体适用于 p ≥ 1，四体适用于 p ≥ 3。2/9 时四体从 m = 130、五体从 m = 253 起成立。阈值未必最优。

## IV · Torus pinning, charge transport and exchange · 环面上的钉扎、电荷泵与交换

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

## V · Disk edges and three entanglement cuts · 圆盘边缘与三种纠缠切割

### H03

**[Paired contribution to low disk counts](papers/05-edge.en.md#diskbound)**

For even p ≥ 2, finite nonzero t, fixed offset j and disk size m > 4j+2+5⌊1+√(1+4j)⌋, the regular count is the two-partition coefficient in (V.3). Only t = 2/3 adds the paired series. At even m this gives 3/2 of the regular count.

**[圆盘低阶零模的配对分支](papers/05-edge.md#diskbound)**

正偶数 p、有限非零 t、固定偏移 j，圆盘电子数 m > 4j+2+5⌊1+√(1+4j)⌋。普通分支的计数为 (V.3) 的双分拆级数系数。仅 t = 2/3 时另加配对级数。偶数 m 的完整计数在该点为普通计数的 3/2。

### F07

**[Low-order ranks for three entanglement cuts](papers/05-edge.en.md#schmidt)**

For the regular spherical state with even p ≥ 2 and fixed finite nonzero t, at each fixed low offset j and with both sides large, the particle, polar-cap and polar-orbital ranks equal coefficient j of the regular series in (V.3). The orbital count h must differ from (2p+1)k/2 by a bounded amount for k retained particles.

**[三种切割下的低阶纠缠秩](papers/05-edge.md#schmidt)**

球面正偶数 p，固定有限非零 t，普通闭壳态。固定低阶角动量偏移 j，两侧均足够大时，粒子、球冠和极区轨道切割的秩均为 (V.3) 中普通分支的第 j 项系数。轨道数 h 与 (2p+1)k/2 之差须有界，k 是保留人数。

### F05

**[Body-order lower bound in an orbital window](papers/05-edge.en.md#window)**

On a sphere at even p ≥ 2, first take a sufficiently large Jain closed shell for each fixed polar window of ℓ orbitals. The minimum order of a common number-conserving Hamiltonian with kernel equal to the Schmidt support across all sectors satisfies liminf b<sub>ℓ</sub>/√ℓ ≥ 2, including signed terms.

**[轨道窗内的体数下界](papers/05-edge.md#window)**

正偶数 p 的球面闭壳 Jain 态。固定 ℓ 个极区轨道，先取足够大球面。一个守粒子数的哈密顿量同时在所有粒子数扇区以 Schmidt 支撑为核所需最低体数 b<sub>ℓ</sub> 满足 liminf b<sub>ℓ</sub>/√ℓ ≥ 2。允许正负抵消。

## VI · Pairing coexistence and bulk energy density · 配对共存和体能量密度

### H01

**[Six-body direction and spherical closed-shell degeneracy](papers/06-pairing.en.md#interpolation)**

For even p ≥ 2, D = 2p+1, N = 2n ≥ 6 and N<sub>φ</sub> = Dn−p−2, the spherical kernel of H(t), including infinity, has dimension one except at t = 2/3 with N = 4k+2 ≥ 10. There the regular and paired states span a two-dimensional kernel.

**[六体方向与球面闭壳简并](papers/06-pairing.md#interpolation)**

正偶数 p，D = 2p+1，N = 2n ≥ 6，N<sub>φ</sub> = Dn−p−2。曲线 H(t) 含无穷远点，零模维数为一，唯一例外为 t = 2/3 且 N = 4k+2 ≥ 10，此时普通态和配对态张成二维核。

### H04

**[Four- and seven-body selection](papers/06-pairing.en.md#seven)**

Within the two-dimensional kernel of H01 the four-body contact A leaves only the paired state and the seven-body contact B only the regular state. Both use fixed local Taylor coefficients.

**[四体和七体接触选支](papers/06-pairing.md#seven)**

在 H01 的二维核内，四体接触 A 单独留下配对态，七体接触 B 单独留下普通态。两种选择均使用固定的局部 Taylor 系数。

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

## VII · First positive energy at two six-body endpoints · 两个六体端点的第一正能量

### J01

**[Gap closure at the pairing endpoint](papers/07-gap.en.md#gap)**

Fix even p ≥ 2 and D = 2p+1. At the pairing endpoint H(∞), the first positive energy is at most C(log N)²/N for all sufficiently large even N on a sphere at N<sub>φ</sub> = DN/2−p−2 and on a fixed-shape torus at N<sub>φ</sub> = DN/2. The bound also holds at total angular momentum zero for spherical N = 4k+2. Contact strengths are fixed in magnetic-length units.

**[配对端点的闭隙](papers/07-gap.md#gap)**

固定正偶数 p，D = 2p+1，六体接触取配对端点 H(∞)。球面 N<sub>φ</sub> = DN/2−p−2、固定形状环面 N<sub>φ</sub> = DN/2，所有充分大偶数 N 的第一正能量至多为 C(log N)²/N。球面 N = 4k+2 在总角动量零扇区也成立。接触强度固定在磁长单位。

### J02

**[Torus gap closure at the zero-parameter six-body endpoint](papers/07-gap.en.md#zero)**

Fix even p ≥ 2 and D = 2p+1 on a fixed-shape torus with N<sub>φ</sub> = DN/2. At fixed contact strengths in magnetic-length units, the first positive energy of the six-body H(0) above all 3D zero modes is at most C(log N)²/N for all sufficiently large even N. The gaps at the three-body Gaffnian and physical Jain points remain open.

**[六体零参数端点的环面闭隙](papers/07-gap.md#zero)**

固定正偶数 p，D = 2p+1，固定形状环面 N<sub>φ</sub> = DN/2。固定磁长单位下的接触强度，六体 H(0) 在全部 3D 个零模后的第一正能量对所有充分大偶数 N 至多为 C(log N)²/N。三体 Gaffnian 和物理 Jain 点的能隙仍未确定。

## VIII · Orbital counting and minimum body order for Laughlin states · Laughlin 态的轨道纠缠计数和最低体数

### E01

**[Finite orbital counting bound](papers/08-laughlin-oes.en.md#bound)**

For every integer m ≥ 1, one orbital cut of a spherical Laughlin state at ν = 1/m gives at most the smaller of the two partition counts in each particle-number and angular-momentum block.

**[有限轨道计数上界](papers/08-laughlin-oes.md#bound)**

球面 Laughlin 态 ν = 1/m，m 为任意正整数。按轨道顺序切一刀，每个粒子数和角动量分块的非零奇异值个数至多为两侧分拆数的较小值。

### E02

**[Exact counting at bosonic 1/2](papers/08-laughlin-oes.en.md#bosons)**

Every block attains the bound at every finite size and single orbital cut. Transposing the partitions on one side produces a positive definite Gram minor.

**[玻色 1/2 的等号](papers/08-laughlin-oes.md#bosons)**

任意有限尺寸、任意单次轨道切割、全部分块都达到上界。转置一侧分拆后，得到正定 Gram 子矩阵。

### E03

**[Exact counting at fermionic 1/3](papers/08-laughlin-oes.en.md#fermions)**

Every block attains the bound for any finite size and single orbital cut. For transposed rectangles a quotient-ring recursion forces total rank C(a+b,a), saturating every block separately.

**[费米 1/3 的等号](papers/08-laughlin-oes.md#fermions)**

任意有限尺寸的每个单次轨道切割都逐块达到上界。两矩形互为转置时，商环递推给出总秩 C(a+b,a)，结合逐块上界即得结论。

### E04

**[Polar orbital ranks at odd Laughlin denominators](papers/08-laughlin-oes.en.md#oddranks)**

For spherical fermionic Laughlin states at ν = 1/m with m = 2r−1 ≥ 3, retain 2 ≤ ℓ ≤ N−1 consecutive polar orbitals. The a-particle block at orbital sum m·a(a−1)/2 + d has rank equal to the number of partitions of d in a rectangle with a rows and ℓ−1−r(a−1) columns. Negative width gives rank zero. The vacuum has rank one.

**[奇分母 Laughlin 态的极区轨道纠缠秩](papers/08-laughlin-oes.md#oddranks)**

球面费米 Laughlin 态 ν = 1/m，m = 2r−1 ≥ 3，保留 2 ≤ ℓ ≤ N−1 个连续极区轨道。a 粒子块在轨道指标和 m·a(a−1)/2 + d 的秩，等于 a 行、ℓ−1−r(a−1) 列矩形内大小为 d 的分拆数。负宽度给零秩，真空块秩一。

### E05

**[Minimum interaction order for the orbital support](papers/08-laughlin-oes.en.md#oddorder)**

In E04, use one positive semidefinite number-conserving Hamiltonian with the Schmidt support as its kernel in every particle sector. Set q = ⌈ℓ/r⌉ and δ = ℓ−1−r(q−1). The minimum order is r for q ≥ r and q plus the indicator of δ ≥ q for q < r. For ℓ ≥ r(r−1) exactly ℓ−r(r−1)+1 independent new r-body annihilation conditions are required. Explicit pair and triple operators are given at 1/5.

**[选出轨道纠缠支撑的最低相互作用体数](papers/08-laughlin-oes.md#oddorder)**

在 E04 的范围内，用同一守粒子数正半定哈密顿量在所有粒子数上以 Schmidt 支撑为核。取 q = ⌈ℓ/r⌉，δ = ℓ−1−r(q−1)。最低体数在 q ≥ r 时为 r，在 q < r 时为 q 加上 δ ≥ q 的指示数。若 ℓ ≥ r(r−1)，恰需 ℓ−r(r−1)+1 个独立的新 r 体湮灭条件。给出 1/5 的显式二体及三体算符。
