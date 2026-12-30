# 文献与结论范围 · Sources and scope

[Overview](README.md) · [核验记录](VERIFICATION.md)

## I　两层序列

- Regnault、Bernevig 与 Haldane 在[第 2 页](https://arxiv.org/pdf/0901.2121#page=2)定义挤压，在[第 3 页](https://arxiv.org/pdf/0901.2121#page=3)列出费米 2/5 根，并在[第 4 页](https://arxiv.org/pdf/0901.2121#page=4)提出单态计数猜想。[A08](papers/01-jain.md#squeezing) 第 21 节据此证明受挤压单态空间与 A02 的聚类核双向包含。第 22、23 节独立证明维数，第 24 节区分线性空间维数 d 与按原文式 (1) 固定根系数后的仿射维数 d−1。第 25 节从低体数条件推出任意组的最优消失阶下界。原猜想对应 p = 2。
- [Mulay、Quinn 与 Shattuck](https://arxiv.org/pdf/1808.10284#page=2) 用带权图和对称化构造关联多项式。[A08](papers/01-jain.md#squeezing) 为每个允许的最大配对数指定一张图，计算配对限制与根系数，证明这些多项式组成整个受挤压单态空间的一组基。
- [Chen 与 Yang，表 I](https://arxiv.org/pdf/2006.15814#page=7) 已给出费米 2/5 态的消失阶序列。A01 的附加信息是首个允许六体通道内的方向。
- [Sreejith 等，第 2 页](https://arxiv.org/pdf/1809.06325#page=2) 在玻色 2/3 模型中研究过同一相对角动量内的四体线性组合。A01 给出对整个非负有效磁通的两层序列适用的六体构造。
- [A05](papers/01-jain.md#minimality) 第 11、12 节给出所有 p 的投影反演、闭壳切片和同磁通检测，供第三篇 B01、C01、C02 使用。五体局部空间的显式生成元使这套检测能作用到 A02 的整个核。对固定 p 和固定有限的相对角动量截断，旋转不变的二至五体项在充分大的闭壳上不能唯一选出目标态。允许逐尺寸选取系数，无需 C02 跨磁通延拓使用的代数分支条件。随尺寸增长的截断、任意无限尾和小尺寸的最优阈值仍未解决。
- [Read 的配对限制](https://arxiv.org/pdf/cond-mat/0601678#page=4) 和 [Ardonne、Kedem 与 Stone 的分组方法](https://arxiv.org/pdf/cond-mat/0409369#page=22) 提供聚类空间过滤的背景。[多体赝势的重数](https://arxiv.org/pdf/cond-mat/0701260#page=3) 解释了固定相对角动量后仍可选择方向的原因。

- [A06](papers/01-jain.md#reduction) 对三至五体逐级限制后只保留每阶一个多重态，另保留六体方向和原二体项。[A07](papers/01-jain.md#contact) 的球面积分逐项还原这个精简模型。若要还原原模型的所有低通道，须对各最高权重数空间的正交基求和。共同截断 T 低于 15p+3 时，所有高体数项也都湮灭 A02 的竞争空间。
- [A09](papers/01-jain.md#rotation) 从式 (18) 的行列式和式 (19) 的两列出发，用球面旋转的权空间分解推导。固定次数的检验能排斥许多多重态。它只要求在指定粒子数和磁通上等核，A06 的最少项数要求在同一磁通上同时匹配二至六粒子的核。[两个核的比较](VERIFICATION.md#rotation)包括加磁通后失效的反例。
- [逐级复核与导数表](VERIFICATION.md#contact-checks) 记录球面归一化、有限尺寸复算与四项下界的适用条件。

## II　三层序列

三层采用与第一篇相同的球面最低朗道能级投影约定。K01 至 K05 的局部允许空间、最小性所用模型族及证书见[第二篇](papers/jain-three.md)与[技术附录](supplement/README.md#k01)。各项截止和有限秩为本稿推导。本文不作优先权判断。

## III　带电扇区

- [未投影 Jain 序列](https://arxiv.org/abs/1910.07725) 涉及多个电子朗道能级。第三篇的电子态只在 LLL 内。
- [Junwei He 关于完全投影 2/5 态的二体和三体限制](https://github.com/OpenRSI-Foundation/physics-commons/issues/716) 是闭壳低体数问题。C01、C02 关注跨磁通使用局域规则时带电扇区的简并性。二者的假设和所求结论不同。
- B03、B04、B06、B07 的完整零模计数使用 I 的具体母模型。C01 要求逐项湮灭，最高权线性条件与磁通无关。C02 允许正负抵消，另有固定有限截断与跨磁通代数分支假设。B04 在提出二体因子后只需三至五体的次数下界。正交性推论需要厄米性或正规性。计数不确定正能激发的能谱顺序。

- [Feigin、Jimbo、Miwa 与 Mukhin，式 (3.7)、(3.8) 与定理 4.2](https://arxiv.org/pdf/math/0112127#page=9) 给出适用的 Jack 降阶公式与三点重合空间的基。B07 采用 β = −1/3，按升序记录指数。文中六体列、配对读出及[整数证书](checks/series_data/)是本稿针对带电零模的计算。B07 也整理了本地工作稿中的双空穴构造及此前 2/5 的配对方法。

- [F03](papers/02-charged.md#manyholes) 用第一篇的局域核、第三篇的投影行和单、双空穴定理。先在逐元次数上限内计算一阶行空间，再用五体与六体条件给出它与整个局域核相等的充分尺寸。标记点的提升使用 [射影空间上同调](https://stacks.math.columbia.edu/tag/01XS)、[Künneth 公式](https://stacks.math.columbia.edu/tag/0BEC) 和[仿射直像](https://stacks.math.columbia.edu/tag/0AVV)。

## IV　静态消元

- [Chen、Bandyopadhyay 与 Seidel](https://arxiv.org/pdf/1702.00706#page=13) 给出 p = 2 的球面相互作用和轨道约定。有限球面与式 (D.1) 的比例由原文式 (31b)、(32) 计算。其他 p 使用本稿另行指定的正权重接触项。静态 Schur 补的零模恒等式是一般的有限维正半定分块矩阵事实。将商空间识别为物理的最低两层 CF 态时要求有效磁通非负。单空穴 2n+2 的计数从 n = 2 起，与 B03 比较时取 n ≥ 4。
- [能量依赖的 Feshbach–Schur 映射](https://arxiv.org/pdf/2105.02058#page=5) 用于区分零能消元和正能本征值问题。D03 至 D07 的长程和谱宽结论只针对文中指定的静态消元。

The papers distinguish the projected and unprojected models, an exact zero-mode count and a rank lower bound, and a fixed-particle separation limit and a thermodynamic gap. No priority claim is made by this index.

- [F04](papers/03-schur.md#particlesupport) 式 (P.16) 采用 [Raicu、Sam、Weyman、Yang 的定理 1.4](https://arxiv.org/pdf/2602.15175#page=2)。二元式次数为 k，幂次为 l，系数式次数 m ≥ k。该定理给出幂映射上的限制满射。两色分解、投影单射的使用及正项的体数下界在本文推导。此处粒子切割保留全部轨道，与第十篇的轨道切割不同。

## V　圆盘边缘与纠缠切割

- Rodriguez、Davenport、Simon 与 Slingerland 用纠缠波函数分析 Jain 态的实空间和粒子切割。[相关工作](https://arxiv.org/abs/1305.5834) [第五篇](papers/05-edge.md#schmidt) 把普通态在三种切割下的低阶秩与六体模型的完整圆盘零模数逐项比较。配对项修正的是后者。

## VI　环面零模与空穴钉扎

- 环面复合费米子态与直接投影的背景见 [Pu、Wu、Jain](https://arxiv.org/pdf/1708.08816#page=10)，模协变性见 [Fremling](https://arxiv.org/pdf/1810.10391)。G01 和 G04 对整个乘积作最低朗道能级正交投影，固定电子边界扭转。JK11 另比较修正逐列投影和单幂 HC。改变内部扭转分配时，它们的总和保持不变。
- [G01](papers/04-torus.md#torus) 单独证明最密磁通下局域核的上界与投影态张成。[G04](papers/04-torus.md#pinning) 分别计算固定位置的核及所有位置的线性张成。这里的计数不确定空穴电荷、交换相位或能隙。
- Jeon、Graham 与 Jain 用 Berry 相位研究复合费米子准粒子的统计。[原文](https://arxiv.org/abs/cond-mat/0307303) 本文另在 [I02–I04](papers/04-torus.md#pump) 中固定环面钉扎条件、几何泵送的平均方式和交换路径。

## VII　环面额外零模与闭隙

边界条件与扭转参数沿用第六篇。平直接触度量、三人合并、局部可区分性、长波密度试探空间与十三电子投影的具体推导见[第七篇](papers/torus-three.md)和[环面技术附录](supplement/README.md#n01)。

## VIII、IX　配对、能量密度与端点能隙

- Simon、Rezayi、Cooper 与 Berdnikov 构造了 2/5 的三体母模型及其配对波函数。[原文](https://arxiv.org/abs/cond-mat/0608376) [第八篇](papers/06-pairing.md#locus) 用 Gaffnian 型试探态证明一个方向族容许零能量密度。[第九篇](papers/07-gap.md#zero) 的零参数端点使用六体模型的整个核。
- Gosset 与 Huang 研究了无挫折格点系统的关联长度与能隙。[原文](https://arxiv.org/abs/1509.06360) [传播估计](papers/07-gap.md#propagation) 在投影的连续费米场中重新证明所需的界。


## X　Laughlin 轨道纠缠谱

- [Hermanns、Chandran、Regnault 与 Bernevig，式 (1)、(2)](https://arxiv.org/pdf/1009.4199#page=2) 提出有限尺寸计数猜想。本文对所有正整数 m 给出上界，证明 m = 2、3 时每个单次切割的各分块均取等号。 [E04–E05](papers/08-laughlin-oes.md#oddranks) 对更高奇数 m 限于 2 ≤ ℓ ≤ N−1 的连续极区轨道，另用[二元式幂映射的限制定理 1.4](https://arxiv.org/pdf/2602.15175#page=2)。
- [Chandran 等](https://arxiv.org/pdf/1102.2218#page=9) 在完整单元数和越界距离满足条件时比较轨道与粒子切割。[Gangl、Gutiérrez、Szwej，推论 5.1](https://arxiv.org/pdf/2507.06220v3#page=14) 证明粒子切割的饱和。轨道切割同时限制行与列，需另证所得子矩阵的秩。
- [Matsumoto，式 (2.5)](https://arxiv.org/pdf/math/0608751#page=3) 给出有限变量范数所用的 Macdonald 公式。[Nazarov 与 Sklyanin](https://arxiv.org/pdf/1212.2781#page=6) 给出 Sekiguchi–Debiard 算符与特征值。Jack 多项式约定另见 Macdonald, *Symmetric Functions and Hall Polynomials*, 第二版，第六章第 10 节。
- [Bai、Gorsky、Kivinen，引理 3.3 与推论 3.4](https://arxiv.org/pdf/1805.01593#page=7) 给出自由系数的乘法核。第十篇引理 7 通过形式坐标变换与[完备化的平坦性](https://stacks.math.columbia.edu/tag/00MB) 处理首一约束。

## XI、XII 及 III、VI 中的投影规则 · Projection conventions

- [Jain 和 Kamilla](https://arxiv.org/pdf/cond-mat/9704031#page=12) 的逐列规则用于球面。与完全投影比较时，保持相同的电子磁通与实际 Jastrow 指数 p。两层球面的参数、六体作用和态间重叠见 [JK01–JK05](JK.md#jk01)。
- [Balram、Tőke、Wójs 和 Jain，式 (11)](https://arxiv.org/pdf/1508.01758#page=4) 给出在整体投影内外各放一份差积的硬核处方。本文的单幂 HC 是相同的投影次序，固定一份差积在内，其余 p−1 份在外。具体的二体相对角动量权重见 [JK01](RESULTS.md#jk01)。
- [Pu、Wu 和 Jain，式 (75)–(76)、(84)](https://arxiv.org/pdf/1708.08816v2#page=13) 给出环面质心因子的处理和逐列导数的修正。[JK11](RESULTS.md#jk11) 单独检查扭转、边界条件、最密核张成及两种投影的零交。
- [Girvin、MacDonald 和 Platzman](https://doi.org/10.1103/PhysRevB.33.2481) 给出投影密度激发的物理背景。[JK08](RESULTS.md#jk08) 问的是球面密度波在 JK 激子空间中精确展开所需的人数。该计数不能确定能量或谱权重。

On the sphere, [Jain and Kamilla](https://arxiv.org/pdf/cond-mat/9704031#page=12) give the columnwise projection rule. Equation (11) of [Balram, Tőke, Wójs and Jain](https://arxiv.org/pdf/1508.01758#page=4) gives the hard-core ordering at p=2. The one-factor prescription here keeps one Vandermonde inside the projector and the remaining p−1 outside. On a torus we use the center-of-mass convention and modified derivative of [Pu, Wu and Jain](https://arxiv.org/pdf/1708.08816v2#page=13). The projected density excitation follows [Girvin, MacDonald and Platzman](https://doi.org/10.1103/PhysRevB.33.2481). The results on local Hamiltonians, kernels and excitation counts are stated with their own hypotheses in the [projection guide](JK.md).

## English source notes

- **I.** [Chen and Yang](https://arxiv.org/pdf/2006.15814#page=7) tabulate the fermionic 2/5 vanishing orders. A01 further selects a direction within the first allowed six-body channel. [Sreejith et al.](https://arxiv.org/pdf/1809.06325#page=2) studied a four-body combination at bosonic 2/3.
- **[A08](papers/01-jain.en.md#squeezing)** uses the [squeezing definition](https://arxiv.org/pdf/0901.2121#page=2) and [fermionic 2/5 root](https://arxiv.org/pdf/0901.2121#page=3) of Regnault, Bernevig and Haldane to prove their [singlet count conjecture](https://arxiv.org/pdf/0901.2121#page=4). Section 21 proves both inclusions with A02. Sections 22–24 give an independent count, distinguishing linear dimension d from affine dimension d−1 at fixed unit root coefficient. Section 25 derives sharp bounds on all subsets. [Mulay, Quinn and Shattuck](https://arxiv.org/pdf/1808.10284#page=2) provide background on symmetrized graph polynomials. A08 assigns a graph to each possible maximum pair count and proves that the resulting states form a basis by computing their restrictions.
- **[A05](papers/01-jain.en.md#minimality)** in Sections 11 and 12 gives the all-p projection argument, closed-shell slices and single-flux tests used in B01, C01 and C02 of Paper III. Explicit generators of the five-particle local space extend the test to the full kernel of A02. For each fixed p and finite relative angular momentum cutoff, rotationally invariant interactions of order at most five cannot isolate the target on sufficiently large shells. The coefficients may change independently at every size, without the algebraic continuation needed for the cross-flux part of C02. Growing cutoffs, arbitrary infinite tails and optimal size thresholds remain outside this result.
- **Methods.** [Read](https://arxiv.org/pdf/cond-mat/0601678#page=4) and [Ardonne, Kedem and Stone](https://arxiv.org/pdf/cond-mat/0409369#page=22) provide background on clustering filtrations. [Simon, Rezayi and Cooper](https://arxiv.org/pdf/cond-mat/0701260#page=3) explain multiplicity within a many-body pseudopotential channel.
- **[A06](papers/01-jain.en.md#reduction) and [A07](papers/01-jain.en.md#contact).** The selected multiplets share the full positive model’s kernel. Contact integrals reproduce the reduced operator exactly. Recovering every excluded lower channel instead requires a sum over its highest-weight multiplicities. At a common cutoff below 15p+3 even higher body orders vanish on the A02 space.
- **[A09](papers/01-jain.en.md#rotation).** The proof uses the determinant rows of (18), the columns of (19) and the weight decomposition under rotations. A fixed-degree test can exclude many multiplets. A09 compares kernels at specified sizes and fluxes. The minimum in A06 requires simultaneous agreement for two through six particles at one flux. The [kernel comparison](VERIFICATION.md#rotation) includes a counterexample at increased flux.
- **III.** The [unprojected Jain sequence](https://arxiv.org/abs/1910.07725) involves multiple electronic Landau levels. [Junwei He’s discussion](https://github.com/OpenRSI-Foundation/physics-commons/issues/716) concerns low-body interactions at closure. C01 and C02 study degeneracy across fluxes in a single electronic Landau level under different hypotheses. B03, B04, B06 and B07 count zero modes of the specified parent in I. C01 assumes separate annihilation by positive terms with flux-independent highest-weight tests. C02 allows signed terms subject to fixed finite cutoffs and the algebraic branch hypothesis across fluxes. Both give lower bounds. B04 leaves positive-energy ordering open.
- **Jack input for B07.** [Feigin, Jimbo, Miwa and Mukhin, Eqs. (3.7), (3.8) and Theorem 4.2](https://arxiv.org/pdf/math/0112127#page=9) supply the Jack translation rule and the basis for vanishing at triple coincidence. We set β = −1/3 and use increasing exponents. The six-body matrix and [integer certificates](checks/series_data/) concern the present model. B07 incorporates the two-hole construction and earlier 2/5 pairing method from local working notes.
- **IV.** [Chen, Bandyopadhyay and Seidel](https://arxiv.org/pdf/1702.00706#page=13) supply the p = 2 spherical model and conventions. Their Eqs. (31b), (32) set the conversion factor in D01. At other p the manuscript specifies its own positive contact weights. D02 uses the kernel identity for a positive block matrix. Compare the [energy-dependent Feshbach–Schur map](https://arxiv.org/pdf/2105.02058#page=5) for spectral questions. D03 through D07 concern the specified static elimination. The physical two-level CF identification assumes nonnegative effective flux. The one-hole count holds for n ≥ 2 and the comparison to B03 uses n ≥ 4.

- **[III · F03](papers/02-charged.en.md#manyholes).** The proof uses the local parent of I and the projected rows and one- and two-hole theorems of III. Imposing a degree cap on the unrestricted row space gives a space whose equality with the local kernel needs a separate size bound. Lifting marked values uses [projective space cohomology](https://stacks.math.columbia.edu/tag/01XS), the [Künneth formula](https://stacks.math.columbia.edu/tag/0BEC) and [affine pushforward](https://stacks.math.columbia.edu/tag/0AVV).
- **[IV · F04](papers/03-schur.en.md#particlesupport).** Equation (P.16) uses [Raicu, Sam, Weyman and Yang, Theorem 1.4](https://arxiv.org/pdf/2602.15175#page=2) for powers of binary forms of degree k. The coefficient restriction is surjective in degree m ≥ k. The paper combines this input with two-component determinants and injectivity on the traced side to bound the body order of positive interactions. A particle cut retains every orbital, unlike the orbital cut in X.

- **VI.** [Pu, Wu and Jain](https://arxiv.org/pdf/1708.08816#page=10) give the background for torus CF states and direct projection. [Fremling](https://arxiv.org/pdf/1810.10391) studies modular covariance. Results G01 and G04 project the full product orthogonally, keeping the electronic twists fixed. JK11 also treats corrected columnwise projection and one-factor HC. [G01](papers/04-torus.en.md#torus) proves an upper bound and spanning at the densest flux. [G04](papers/04-torus.en.md#pinning) counts the fixed-position kernel and the span obtained by varying positions. These results alone do not establish the hole charge, exchange phase or a spectral gap.
- **VI, response.** Jeon, Graham and Jain calculated Berry phases of composite-fermion quasiparticles. [Original paper](https://arxiv.org/abs/cond-mat/0307303) The [transport and exchange arguments](papers/04-torus.en.md#pump) here specify a torus, pinning conditions, averaging and a path for quasiholes.
- **X.** [Hermanns et al.](https://arxiv.org/pdf/1009.4199#page=2) proposed the finite-size orbital count. The restricted comparison of [Chandran et al.](https://arxiv.org/pdf/1102.2218#page=9) and the particle-cut result of [Gangl et al.](https://arxiv.org/pdf/2507.06220v3#page=14) concern different rank statements. Paper X bounds the orbital blocks at every Laughlin exponent and proves saturation for 2 and 3. [E04–E05](papers/08-laughlin-oes.en.md#oddranks) apply [the restriction theorem for powers of binary forms, Thm. 1.4](https://arxiv.org/pdf/2602.15175#page=2) to higher odd m with 2 ≤ ℓ ≤ N−1 consecutive polar orbitals.
- **Mathematical inputs for X.** [Matsumoto](https://arxiv.org/pdf/math/0608751#page=3) gives the finite norm formula and [Nazarov and Sklyanin](https://arxiv.org/pdf/1212.2781#page=6) the eigenoperators. Lemma 7 transfers the free-coefficient annihilator of [Bai, Gorsky and Kivinen](https://arxiv.org/pdf/1805.01593#page=7) to a monic polynomial using formal coordinates and [flat completion](https://stacks.math.columbia.edu/tag/00MB).
- **V.** Rodriguez, Davenport, Simon and Slingerland studied real-space and particle entanglement of composite-fermion states using entanglement wavefunctions. [Original paper](https://arxiv.org/abs/1305.5834) [Paper V](papers/05-edge.en.md#schmidt) compares three ranks of the regular state with the full disk character of the six-body model.
- **VIII and IX.** Simon, Rezayi, Cooper and Berdnikov gave a paired trial state at 2/5 and a three-body parent. [Original paper](https://arxiv.org/abs/cond-mat/0608376) The [zero-energy locus](papers/06-pairing.en.md#locus) uses a Gaffnian-type witness. [J02](papers/07-gap.en.md#zero) concerns the full zero space of a different six-body Hamiltonian.
- **IX.** Gosset and Huang related correlation length and gap for frustration-free lattice systems. [Original paper](https://arxiv.org/abs/1509.06360) The [propagation argument](papers/07-gap.en.md#propagation) derives its estimates for projected continuum fields.

The model-specific three-level arguments in [II](papers/jain-three.en.md) and [VII](papers/torus-three.en.md) use the [technical supplement](supplement/README.md). The local checks have no bearing on priority.
