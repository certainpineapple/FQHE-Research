# Jain–Kamilla and hard-core projection · JK 与单幂硬核投影

[Overview · 总览](README.md) · [All results · 成果索引](RESULTS.md) · [Proofs · 证明](supplement/README.md#jk01) · [Exact local calculations · 局部复算](checks/jk/README.md) · [Review · 复核范围](supplement/REVIEW.md)

For fully polarized electrons at positive effective field, projecting each column of a composite-fermion determinant changes the relative amplitudes when electrons meet. With two filled Λ levels, one six-electron interaction detects the difference. The links below lead to the physical statement and its proof in each language.

对正向有效磁场下的自旋极化电子，逐列投影会改变电子靠近时的相对振幅。填满两条复合费米子 Λ 能级时，一个六体相互作用就能分辨这种差异。下表按物理问题列出正文与证明。

| Paper | English | 中文 | IDs |
|---|---|---|---|
| XI | [Two filled levels on the sphere](papers/jk-two.en.md#microscopic) · [PDF](pdf/jk-two.en.pdf) | [球面两层的母模型与激发](papers/jk-two.md#microscopic) · [PDF](pdf/jk-two.pdf) | [JK01](#jk01) · [JK02](#jk02) · [JK03](#jk03) · [JK04](#jk04) · [JK05](#jk05) · [JK06](#jk06) · [JK07](#jk07) · [JK08](#jk08) |
| III | [Quasihole spaces](papers/02-charged.en.md#fluxholes) · [PDF](pdf/02-charged.en.pdf) | [准空穴空间](papers/02-charged.md#fluxholes) · [PDF](pdf/02-charged.pdf) | [JK09](#jk09) · [JK10](#jk10) |
| VI | [Torus kernels](papers/04-torus.en.md#densest) · [PDF](pdf/04-torus.en.pdf) | [环面最密核](papers/04-torus.md#densest) · [PDF](pdf/04-torus.pdf) | [JK11](#jk11) |
| XII | [Three or more filled levels](papers/jk-higher.en.md#vortexrules) · [PDF](pdf/jk-higher.en.pdf) | [三层及更高层](papers/jk-higher.md#vortexrules) · [PDF](pdf/jk-higher.pdf) | [JK12](#jk12) · [JK13](#jk13) · [JK14](#jk14) · [JK15](#jk15) · [JK16](#jk16) · [JK17](#jk17) · [JK18](#jk18) |

**Lean 4 · 完整形式化证明** · [JK01](lean/COVERAGE.md#jk01) · [JK02](lean/COVERAGE.md#jk02) · [JK04](lean/COVERAGE.md#jk04)

The Jastrow exponent p is positive and even. JK denotes the Jain–Kamilla prescription on the sphere. The torus requires the Pu–Wu–Jain correction. HC retains one Vandermonde factor inside the full projection and the other p−1 outside it. Overlaps refer to absolute amplitudes between normalized states.

p 表示实际 Jastrow 指数，取正偶数。球面 JK 指 Jain–Kamilla 逐列投影，环面另用 Pu–Wu–Jain 修正。单幂 HC 把一份范德蒙德因子放入整体投影，另 p−1 份留在投影外。重叠均指归一化态内积的绝对值。

## XI · Two filled levels on the sphere · 球面两层的母模型与激发

### JK01

**[From JK to one-factor hard-core projection](papers/jk-two.en.md#microscopic)** · [Proof](papers/jk-two.en.md#projectionproof)

For two filled levels on the sphere, take N=2n≥6 and positive even p, with limiting filling 2/(2p+1). Let Φ₂ denote the filled determinant and Δ the Vandermonde factor. For positive integer q, project Φ₂Δ<sup>q</sup> to the lowest Landau level at flux q(N−1)+n−2, then multiply by Δ<sup>p−q</sup>. Division is exact for q&gt;p. With t=3+1/q, the fixed-N limit q→∞ gives JK, q=p gives full projection, and q=1 gives one-factor hard-core projection (HC). HC retains nonzero pair weight at M=p−1.

**[从 JK 到单幂硬核投影](papers/jk-two.md#microscopic)** · [证明](papers/jk-two.md#projectionproof)

球面两层闭壳 N=2n≥6，p 为正偶数，极限填充率 2/(2p+1)。令 Φ₂ 为满两层行列式，Δ 为一份差积。对正整数 q，把 Φ₂Δ<sup>q</sup> 投影到磁通 q(N−1)+n−2 的最低朗道能级，再乘 Δ<sup>p−q</sup>。q&gt;p 时整除。写 t=3+1/q，固定 N 取 q→∞ 得 JK，q=p 得完全投影，q=1 得单幂硬核投影（HC）。HC 在二体 M=p−1 有非零权重。

[Lean 4 · JK01](lean/COVERAGE.md#jk01)

### JK02

**[Selecting each point by varying one six-body multiplet](papers/jk-two.en.md#parent)** · [Proof](papers/jk-two.en.md#parentproof)

At N<sub>φ</sub>=p(N−1)+n−2 under JK01, the two- through five-body constraints leave ⌊(n+1)/2⌋ singlets. Varying one penalized multiplicity direction, with its entire magnetic multiplet at six-particle M=15p+3, gives a unique densest zero mode at every 3≤t≤4. The spherical inner product and highest-weight projection fix the direction.

**[逐点改变一个六体多重态选出曲线上各态](papers/jk-two.md#parent)** · [证明](papers/jk-two.md#parentproof)

JK01 所述两层球面闭壳取 N<sub>φ</sub>=p(N−1)+n−2。二至五体约束共同留下 ⌊(n+1)/2⌋ 个单态。改变六体 M=15p+3 内一个完整多重态的受罚方向，对每个 3≤t≤4 都有唯一最密零模。该方向由球面物理内积及最高权投影确定。

[Lean 4 · JK02](lean/COVERAGE.md#jk02)

### JK03

**[Common support and minimal body order](papers/jk-two.en.md#support)** · [Proof](papers/jk-two.en.md#supportproof)

Fix positive even p. JK and full projection have identical support in each fixed two- through five-body short-range window on sufficiently large two-level shells. With fixed body order, a uniform finite cutoff and a common rotational scalar per group size, nondegenerate selection of either state on an unbounded shell sequence requires and admits order six and cutoff 15p+3, even with signed terms. At 2/5 the penalty directions within the low-body allowed space approach an angle of 2.096544° in the plane. The lower bound on interaction order here concerns JK and full projection only.

**[支撑相同的范围与六体最小性](papers/jk-two.md#support)** · [证明](papers/jk-two.md#supportproof)

固定正偶 p。充分大的两层球面闭壳上，JK 与完全投影在二至五体任一固定短程窗口中支撑相同。在固定最高体数、统一有限截止且同体数各组作用同一旋转标量的模型中，沿无界闭壳序列非简并选出任一态最少需要六体、截止 15p+3，允许正负相消。2/5 的两条受罚方向在低体允许空间中的平面极限夹角约 2.096544°。最小体数下界未推广到 HC。

### JK04

**[Minimum number of directions preserving every zero mode](papers/jk-two.en.md#reduction)** · [Proof](papers/jk-two.en.md#reductionproof)

At fixed t in JK02, use the same rotationally invariant list across particle numbers at each flux. To reproduce the kernel at all fluxes and particle numbers after removing the constant term, the smallest uniform bound on the sum of multiplicity-block ranks is p/2+3. At 2/5 one specified direction at each of (3,3), (4,10), (5,20) and (6,33) suffices. This fixes the kernel without specifying the positive spectrum.

**[保持全部零模的最少赝势方向](papers/jk-two.md#reduction)** · [证明](papers/jk-two.md#reductionproof)

对 JK02 的 3≤t≤4 模型，要求每个磁通下各粒子数共用旋转标量清单并在全部磁通和人数上等核。扣除常数项后，以各重数块秩之和计，最小统一上限为 p/2+3。2/5 仅需 (k,M)=(3,3)、(4,10)、(5,20)、(6,33) 各一条指定方向。相同的零模空间不固定正能谱。

[Lean 4 · JK04](lean/COVERAGE.md#jk04)

### JK05

**[Local energy cost and exponential orthogonality](papers/jk-two.en.md#orthogonality)** · [Proof](papers/jk-two.en.md#energyproof)

Fix positive even p and positive lower-body couplings. Use either the specified fixed Taylor strengths or a full multiplet projector with fixed positive coupling per unordered sextet. For all large shells and s,t∈[3,4], the energy per electron of state t in model s is bounded above and below by positive multiples of (s−t)². The probability of measuring the six-body term at most aN(s−t)² is at most exp[−bN(s−t)²]. The normalized overlap amplitude is at most exp[−cN(s−t)²]. The positive constants a,b,c are independent of N,s,t. No uniform gap is assumed.

**[局域能量代价与指数正交](papers/jk-two.md#orthogonality)** · [证明](papers/jk-two.md#energyproof)

固定正偶 p 和低体正耦合，采用文中固定的 Taylor 强度或每个无序六人组固定正耦合的完整多重态投影。充分大闭壳上，s,t∈[3,4] 时，态 t 在模型 s 中的每电子能量与 (s−t)² 双向可比。测量六体项得到不超过 aN(s−t)² 的概率至多 exp[−bN(s−t)²]，两归一化态的重叠振幅至多 exp[−cN(s−t)²]。a,b,c 为独立于 N,s,t 的正常数。证明无需一致能隙。

### JK06

**[An exact exponential of double CF excitations](papers/jk-two.en.md#pairs)** · [Proof](papers/jk-two.en.md#pairproof)

For the closed shells of JK01 with n≥p/2+2 a pure double excitation T₂ gives Y(t) ∝ 𝒥 exp[(t−3)T₂] Φ₂, with 𝒥 the JK map. For open shells fix N, p=2r and effective flux d with N≥6, N≤2d+4 and r≤d≤r(N−2)−3. A single T₂ realizes full projection for all inputs in the two lowest levels. Set γ<sub>q</sub>=(d+2)q/[q(N−1)+d+2]. Rescale each component of Λ₁ occupation j by (γ<sub>p</sub>/γ<sub>r</sub>)<sup>j</sup>, then apply exp(T₂/p) followed by the JK map.

**[双 CF 激发的精确指数表示](papers/jk-two.md#pairs)** · [证明](papers/jk-two.md#pairproof)

在 JK01 的闭壳上，若 n≥p/2+2，一个纯双激发算符 T₂ 给出 Y(t) ∝ 𝒥 exp[(t−3)T₂] Φ₂，其中 𝒥 为 JK 映射。开壳时固定 N、p=2r 和有效磁通 d，要求 N≥6、N≤2d+4、r≤d≤r(N−2)−3。所有低两层输入可共用一个 T₂ 来实现完全投影。令 γ<sub>q</sub>=(d+2)q/[q(N−1)+d+2]。先按 Λ₁ 占据数 j 乘以 (γ<sub>p</sub>/γ<sub>r</sub>)<sup>j</sup>，再依次施加 exp(T₂/p) 和 JK 映射。

### JK07

**[CF promotions required across projections](papers/jk-two.en.md#cost)** · [Proof](papers/jk-two.en.md#costproof)

On two-level closed shells with N≥6 and fixed positive even p, exact JK expansions of the fully projected or HC state require a minimum of 2⌊(N−2)/4⌋ simultaneous promotions. The least total level-jump cutoff is Θ(N²). Between JK and full projection, keep one filled-shell vacuum fixed and approximate it by arbitrary linear combinations of configurations projected with the other prescription. A fixed overlap amplitude threshold 0&lt;ε≤1 requires Θ(N) simultaneous promotions in either direction.

**[跨投影展开需要提升的 CF 人数](papers/jk-two.md#cost)** · [证明](papers/jk-two.md#costproof)

两层闭壳固定正偶 p，N≥6。用 JK 构型精确展开完全投影或 HC 态，最少须允许 2⌊(N−2)/4⌋ 人同时升层，总升层数最小截止为 Θ(N²)。在 JK 与完全投影之间，固定一端为满壳真空，另一端允许投影构型的任意线性组合。达到固定重叠振幅下限 0&lt;ε≤1 的同时升层人数截止在两个方向均为 Θ(N)。

### JK08

**[JK excitons required for an electronic density wave](papers/jk-two.en.md#density)** · [Proof](papers/jk-two.en.md#densityproof)

On 2/5 JK spherical closed shells with N≥10, a nonzero Girvin–MacDonald–Platzman density wave needs exactly two JK excitons at L=2 and three at 3≤L≤N<sub>φ</sub>. For N≥6, superpositions within the bands of one and two extra defects can give the same electronic single-exciton quadrupole ray. In each magnetic component of the single-exciton quadrupole space the compressed three-body M=3 contact has rank one, and the full four-body M=10 contact is strictly positive on its one-dimensional kernel.

**[电子密度波所需的 JK 激子数](papers/jk-two.md#density)** · [证明](papers/jk-two.md#densityproof)

球面 2/5 JK 闭壳 N≥10，非零 Girvin–MacDonald–Platzman 密度波的精确表示在 L=2 最少需要两个 JK 激子，在 3≤L≤N<sub>φ</sub> 最少需要三个。对 N≥6，允许带内叠加时，缺陷增量 1 和 2 可给出相同的四极单激子电子射线。四极单激子空间内每个磁分量的三体 M=3 接触项秩一，完整四体 M=10 接触项在其一维核上严格为正。

## III · Quasihole spaces · 准空穴空间

### JK09

**[Quasihole counting for three projection prescriptions](papers/02-charged.en.md#fluxholes)** · [Proof](papers/02-charged.en.md#fluxholesproof)

For two filled levels on the sphere take N=2n≥4 and fixed positive even p, with limiting filling 2/(2p+1). Adding a fixed number δ<sub>φ</sub>≥1 of flux quanta gives h=2δ<sub>φ</sub> holes. For each of JK, full projection and one-factor HC, the dimensions of the lowest CF branch, the projected two-level hole space and the full kernel approach the ratio 1 ∶ 2<sup>h</sup> ∶ 3<sup>h</sup>. Angular momentum counts hold for every closed shell with one added flux quantum. For larger increments, n≥13δ<sub>φ</sub>−1 suffices for the counting formula.

**[三种投影的准空穴计数](papers/02-charged.md#fluxholes)** · [证明](papers/02-charged.md#fluxholesproof)

球面两层闭壳 N=2n≥4，固定正偶数 p，极限填充为 2/(2p+1)。固定增加的磁通数 δ<sub>φ</sub>≥1，空穴数 h=2δ<sub>φ</sub>。对 JK、完全投影和单幂 HC 中的每一种，最低 CF 支、两层留洞的投影像、完整零模空间的维数比各趋于 1 ∶ 2<sup>h</sup> ∶ 3<sup>h</sup>。增加一个磁通的角动量计数覆盖每个闭壳，增加两个或更多磁通时，n≥13δ<sub>φ</sub>−1 是计数公式的充分条件。

### JK10

**[Maximum overlap of complete quasihole spaces](papers/02-charged.en.md#kernelangles)** · [Proof](papers/02-charged.en.md#kernelanglesproof)

For two filled levels on the sphere take N=2n and fix positive even p and 0&lt;ε&lt;1/10. The number of added flux quanta δ<sub>φ</sub> may vanish or grow with N, subject to 0≤δ<sub>φ</sub>/N≤1/10−ε. On sufficiently large shells and for t,u∈[3,4], the maximum overlap amplitude between the two full kernels is at most exp[−cN(t−u)²], with c&gt;0 independent of N, added flux and t,u. With one added flux quantum and N≥14 the kernels for distinct real t,u≥3 intersect trivially.

**[完整准空穴空间的最大重叠](papers/02-charged.md#kernelangles)** · [证明](papers/02-charged.md#kernelanglesproof)

球面两层闭壳 N=2n，固定正偶数 p 和 0&lt;ε&lt;1/10。增加的磁通数 δ<sub>φ</sub> 可为零，也可随 N 增长，要求 0≤δ<sub>φ</sub>/N≤1/10−ε。在充分大闭壳上，参数 t,u∈[3,4] 的两个完整零模空间之间，最大重叠振幅至多 exp[−cN(t−u)²]，c&gt;0 与 N、额外磁通及 t,u 无关。只增加一个磁通且 N≥14 时，不同实参数 t,u≥3 对应的两核交集为零。

## VI · Torus kernels · 环面最密核

### JK11

**[Densest torus kernels for three projections](papers/04-torus.en.md#densest)** · [Proof](papers/04-torus.en.md#seedproof)

Fix a torus and common electronic twists on both cycles. Let p be positive and even, N=2n≥6, N<sub>φ</sub><sup>∗</sup>=n and N<sub>φ</sub>=(2p+1)n. Retain all center-of-mass factors and choose any compatible split of the twists. For two filled Λ levels, corrected columnwise Pu–Wu–Jain projection, full projection and the specified one-factor HC prescription correspond to t=3, 3+1/p and 4, respectively. In each case the orbit of one seed under both elementary collective magnetic translations spans the full (2p+1)-dimensional densest zero-mode space of the corresponding local Hamiltonian. The first two spaces intersect trivially.

**[环面上三种投影的完整最密核](papers/04-torus.md#densest)** · [证明](papers/04-torus.md#seedproof)

在同一环面上固定两个周期的共同电子扭转。取正偶数 p，N=2n≥6，N<sub>φ</sub><sup>∗</sup>=n，N<sub>φ</sub>=(2p+1)n。保留所有质心因子，任选相容的扭转分配。对两条满 Λ 层，Pu–Wu–Jain 修正逐列投影、完全投影和指定的单幂 HC 分别对应 t=3、3+1/p、4。每种处方只需一份种子，其在两个基本整体磁平移下的轨道就张满相应局域母哈密顿量的 2p+1 维最密零模空间。前两个空间的交集为零。

## XII · Three or more filled levels · 三层及更高层

### JK12

**[Isolated projections and continuous paths at 3/7](papers/jk-higher.en.md#vortexrules)** · [Proof](papers/jk-higher.en.md#paths) · [Normalization and inversion](papers/jk-higher.en.md#reduction) · [Level cutoff](papers/jk-higher.en.md#levelcutoff)

On 3/7 spherical closed shells take N=3n≥9 and N<sub>φ</sub>=7n−5. In the normalized continuation with the same shared and private powers for every pair, exactly three finite complex parameter choices are pole-free. They give JK, full projection and one-factor HC. Independent displacements of the two vortices allow a real-analytic path through all three states that leaves their span. Truncating each electron’s intermediate Landau levels at the first excited level yields a fourth independent state.

**[3/7 的离散投影与连续路径](papers/jk-higher.md#vortexrules)** · [证明](papers/jk-higher.md#paths) · [归一化与参数反解](papers/jk-higher.md#reduction) · [逐电子截断](papers/jk-higher.md#levelcutoff)

球面 3/7 闭壳 N=3n≥9，N<sub>φ</sub>=7n−5。限定每对电子的共享幂、私有幂相同，采用文中的归一延拓。有限复参数中恰有 JK、完全投影和单幂 HC 三个无极点解。允许两份涡旋独立位移后，一条实解析路径穿过三态，中间会离开三态的线性张成空间。逐电子把中间朗道能级截到第一激发级还给出线性独立的第四态。

### JK13

**[A common three-state kernel and one-channel selection at 3/7](papers/jk-higher.en.md#commonspan)** · [Proof](papers/jk-higher.en.md#threebranches) · [Positive terms](papers/jk-higher.en.md#positiveterms) · [Local support](papers/jk-higher.en.md#localsupport)

On the sphere at 3/7, positive terms through order nineteen with cutoff 374 have the three-state span as their densest kernel. A single six-body M=26 direction selects any one state for N≥12. The first shell uses a five-body M=18 direction. On sufficiently large shells, positive local terms of fixed finite order and cutoff annihilating a superposition annihilate each participating branch.

**[3/7 三态共同核与单方向选态](papers/jk-higher.md#commonspan)** · [证明](papers/jk-higher.md#threebranches) · [正项与辅助幂](papers/jk-higher.md#positiveterms) · [局域支撑](papers/jk-higher.md#localsupport)

球面 3/7 有最高十九体、截止 374 的逐组正项模型，最密核恰为三态张成。N≥12 时用一条六体 M=26 方向任选其一，首个闭壳用五体 M=18。充分大壳上，固定有限体数和截止的逐组正项若湮灭三态的叠加，就分别湮灭每个参与分支。

### JK14

**[Minimum order ten for JK at 3/7](papers/jk-higher.en.md#minimumorder)** · [Proof](papers/jk-higher.en.md#tenbody) · [Local support](papers/jk-higher.en.md#localsupport) · [Extra singlet](papers/jk-higher.en.md#extrasinglet) · [Nine-body count](papers/jk-higher.en.md#ninebodycount)

On the 3/7 sphere let N=3n. Use the same positive semidefinite rotational scalar for all groups of a given size and fixed finite cutoffs for each size. Selecting JK as the unique densest zero mode on every sufficiently large shell requires order ten. The specified nine-body terms through M=76 and one ten-body M=93 direction suffice. Any model of order at most nine that keeps JK at zero energy retains another singlet on infinitely many shells. For a separate, specified nine-body model through M=77 with n≥50, the nullity is two if n is 1 modulo 3 and one otherwise.

**[3/7 JK 的十体最小性](papers/jk-higher.md#minimumorder)** · [证明](papers/jk-higher.md#tenbody) · [局域支撑](papers/jk-higher.md#localsupport) · [额外单态](papers/jk-higher.md#extrasinglet) · [九体核的计数](papers/jk-higher.md#ninebodycount)

球面 3/7 闭壳 N=3n。同体数各组取相同的旋转不变半正定项，各体的相对角动量截止固定有限。要在每个充分大闭壳唯一最密地选出 JK，最低需要十体。九体 M≤76 的指定约束加一条十体 M=93 方向足够。只用九体及以下且保持 JK 零能的模型在无穷多个闭壳上都保留另一条单态。对文中另一个指定的纯九体 M≤77 模型，n≥50 时，n 除以 3 余 1 则有两个零模，其余只有一个。

### JK15

**[Switching two projections at 3/7 with ten-body terms](papers/jk-higher.en.md#endpointswitch)** · [Proof](papers/jk-higher.en.md#tenbody) · [Six-body angle](papers/jk-higher.en.md#contactangle)

For N=3n≥12 on the 3/7 sphere, adding one full ten-body M=95 multiplet projector per endpoint to the specified common terms of orders four through ten selects JK and full projection, respectively, as unique densest zero modes. Take identical positive semidefinite rotational scalars for groups of each size, fixed finite cutoffs, total interaction order at most ten and ten-body cutoff at most 95. If adding one direction per endpoint in the same sector to a common interaction must give unique zero modes on all sufficiently large shells, that sector must be ten-body M=95. The six-body M=26 support lines approach an angle of 1.999523°. The angle alone gives neither a positive lower bound on cross energy per particle nor an exponential overlap bound.

**[3/7 两种投影的十体切换](papers/jk-higher.md#endpointswitch)** · [证明](papers/jk-higher.md#tenbody) · [六体夹角](papers/jk-higher.md#contactangle)

球面 3/7 闭壳 N=3n≥12。在指定的四至十体共同项上，两端各加一条十体 M=95 的完整多重态投影，分别唯一最密地选出 JK 和完全投影。若同体数各组取相同的旋转不变半正定项、各体截止固定有限、共同项与选态项合计最高十体且十体截止不超过 95，要求在所有充分大闭壳上给两端各加同一档的一条方向并分别得到唯一零模，则只能选十体 M=95 档。两态的六体 M=26 支撑线夹角趋于约 1.999523°。夹角本身不能推出正的交叉能量密度下界或指数正交。

### JK16

**[Continuous parents of order at most nine at 3/13](papers/jk-higher.en.md#continuouscontrol)** · [Proof](papers/jk-higher.en.md#arcparents) · [Parameters](papers/jk-higher.en.md#reduction) · [One-factor HC](papers/jk-higher.en.md#positiveterms)

On 3/13 shells with N=3n≥9 the uniform-power extension has a regular two-dimensional image. Along two specified arcs joining full projection and JK, continuous parents of order at most nine have a unique densest zero mode. The stated six-body M=56 amplitude ratio divided by −12 increases strictly from 17/13 to 8/5 along each arc separately. One-factor HC lies off the arcs and has a separate unique-zero-mode construction through order ten. The infinite shared-power limit differs from JK.

**[3/13 的连续九体母模型](papers/jk-higher.md#continuouscontrol)** · [证明](papers/jk-higher.md#arcparents) · [参数坐标](papers/jk-higher.md#reduction) · [单幂 HC 的构造](papers/jk-higher.md#positiveterms)

球面 3/13 闭壳 N=3n≥9。统一幂延拓给出二维正则射影像。连接完全投影和 JK 的两条指定弧上存在连续的至多九体唯一最密母模型，文中六体 M=56 振幅比除以 −12 后沿每条弧分别从 17/13 严格增至 8/5。弧外单幂 HC 另有至多十体的唯一零模构造。纯共享幂趋于无穷不再得到 JK。

### JK17

**[Filled levels and the dimension of the projection family](papers/jk-higher.en.md#regularity)** · [Proof](papers/jk-higher.en.md#polecriterion) · [Projection and normalization](papers/jk-higher.en.md#reduction)

On the sphere at ν=ℓ/(ℓp+1), fix ℓ≥3 and positive even p. Within the stated real extension of uniform shared and private powers, sufficiently large shells admit finitely many candidates for regular rays when p&lt;2(ℓ−1), and a two-dimensional image when p≥2(ℓ−1). For ℓ=4, p=2 and p=4 give exactly three and eight regular rays, respectively.

**[满层数与投影族的维数](papers/jk-higher.md#regularity)** · [证明](papers/jk-higher.md#polecriterion) · [投影与归一化](papers/jk-higher.md#reduction)

球面 ν=ℓ/(ℓp+1)，固定 ℓ≥3 与正偶 p。限于统一共享幂与私有幂的指定实延拓，在充分大闭壳上，p&lt;2(ℓ−1) 时无极点非零态只有有限个候选，p≥2(ℓ−1) 时射影像为二维。ℓ=4 时，p=2、4 分别恰有三、八条正则射线。

### JK18

**[Exponentially many competing zero modes at 4/9](papers/jk-higher.en.md#fourlevels)** · [Proof](papers/jk-higher.en.md#nonagon)

On sufficiently large 4/9 shells, consider identical positive rotational scalars at each order, arbitrary fixed finite cutoffs through order eight, nine-body terms only through M=71 and no higher terms. Keeping JK at zero energy leaves exponentially many zero modes. One nine-body M=72 direction removes the explicit competitor family in the proof. Whether order nine suffices for uniqueness remains open.

**[4/9 的指数多竞争零模](papers/jk-higher.md#fourlevels)** · [证明](papers/jk-higher.md#nonagon)

球面 4/9 的充分大闭壳上，若相同体数各组用相同旋转正项，八体及以下截止任意固定有限，九体仅取 M≤71，且无更高体项，保留 JK 零能就留下指数多零模。一条九体 M=72 方向可以排除证明所构造的竞争族。九体能否单独选出唯一 JK 零模仍未确定。
