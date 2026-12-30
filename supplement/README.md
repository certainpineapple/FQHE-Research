# Technical supplement · 技术附录

[研究导读 · Overview](../README.md) · [成果编号 · Results](../RESULTS.md) · [审核记录 · Review](REVIEW.md) · [复算入口 · Reproduction](CHECKS.md)

[离线阅读器 · Offline reader](reader.html)　[下载完整仓库 · Download repository](https://github.com/certainpineapple/FQHE-Research/archive/refs/heads/main.zip)

解压后在浏览器打开 <code>supplement/reader.html</code>，按编号或正文检索。中文原始推导已内嵌，跳转到中英文单篇证明及计算程序需保留相邻目录。

Open <code>supplement/reader.html</code> after extracting the archive. The reader embeds the original Chinese notes and links to proofs in both PDF editions. Keep the adjacent folders for PDF and code links.

[双语索引](../RESULTS.md)涵盖全部十二篇。JK01–JK18 的证明直接编入第 XI、III、VI 和 XII 篇，下面列出[证明入口](#jk01)。此前 22 项结果的 162 份中文推导原稿按原卷保留。

The [bilingual index](../RESULTS.md) covers all twelve papers. The [eighteen projection results](#jk01) have proof appendices in Papers XI, III, VI and XII. The 162 original Chinese documents for 22 earlier results retain their original numbering.

全量构建会刷新离线页面。只改附录文本时可用 <code>python -B supplement/refresh_reader.py</code> 单独更新。

各卷内部沿用原推导的公式号。符号按卷读取，原推导中的 F 表示电子磁通 Nφ，玻色稿的 F* 是目标电子磁通。正文统一用 Nφ 与有效磁通 Nφ*。涉及自旋时，[L] 是自旋 L，第三篇的 Wⱼ 是自旋 j/2。多空穴与升层技术稿将后者记为 Vⱼ。各技术稿的进一步推论只作推导背景，成果范围以编号命题为准。

These Chinese technical derivations use local equation numbers. In the source calculations F denotes electronic flux Nφ. In the boson notes F* denotes the target electronic flux. The hole and promotion notes may label spin by twice its physical value. The bilingual article statements set the scope of each result. Further observations in the source notes have no separate review status.

[十四人共同引理 · Four-center correction](proofs/sphere/four-centers.md) replaces the superseded Laurent-rank argument in the sphere, compact-model and charged proofs. The [direct integer check](checks/sphere/audit_direct.py) starts from the differential determinants.

## II · Three-level Jain parents and their minimum interaction order · 三层 Jain 母哈密顿量与最小体数

### K01

[正文 · 3/7 闭壳的十体母模型](../papers/jain-three.md#sphere) · [Ten-body parent at 3/7](../papers/jain-three.en.md#sphere) · [中文证明](../papers/jain-three.md#projection) · [English proof](../papers/jain-three.en.md#projection)

逐组极点切片、下降、完整收缩与各临界矩阵。九人另证。 · Pole descent, full fusion and the nine-particle exception.

[theorem](proofs/sphere/theorem.md) · [descent](proofs/sphere/descent.md) · [ranks](proofs/sphere/ranks.md) · [four-centers](proofs/sphere/four-centers.md) · [Jain37 15](proofs/sphere/Jain37_15.md) · [复算 · Code](checks/sphere/)

### K02

[正文 · 3/7 的体数和十体截止](../papers/jain-three.md#minimum) · [Interaction order and ten-body cutoff at 3/7](../papers/jain-three.en.md#minimum) · [中文证明](../papers/jain-three.md#separation) · [English proof](../papers/jain-three.en.md#separation)

十体上界与九体排除分别论证。 · Graph witnesses and signed cancellation on a finite sphere.

[minimum](proofs/sphere/minimum.md) · [sphere](proofs/sphere/sphere.md) · [lower10](proofs/sphere/lower/lower10.md) · [seven](proofs/sphere/lower/seven.md) · [复算 · Code](checks/sphere/)

### K03

[正文 · 三层序列从 p = 3 起的六体模型](../papers/jain-three.md#vortices) · [Six-body parents from p = 3 on](../papers/jain-three.en.md#vortices) · [中文证明](../papers/jain-three.md#orders) · [English proof](../papers/jain-three.en.md#orders)

§§1–4 给上界，§§5–10 排除低阶，§11 为证书。 · Upper bound §§1–4, obstruction §§5–10, certificates §11.

[proof](proofs/six/proof.md) · [复算 · Code](checks/six/)

### K04

[正文 · 玻色 3/4 的最密零模](../papers/jain-three.md#bosons) · [Densest bosonic zero mode at 3/4](../papers/jain-three.en.md#bosons) · [中文证明](../papers/jain-three.md#bosonproof) · [English proof](../papers/jain-three.en.md#bosonproof)

附录 L–O 只排除指定切片族。 · The witness in L–O applies within the determinant family.

[proof](proofs/boson/proof.md) · [finite](proofs/boson/finite.md) · [interpolation](proofs/boson/interpolation.md) · [minimal](proofs/boson/minimal.md) · [复算 · Code](checks/boson/)

### K05

[正文 · 3/7 的少数多重态实现](../papers/jain-three.md#channels) · [Sparse multiplet realizations at 3/7](../papers/jain-three.en.md#channels) · [中文证明](../papers/jain-three.md#recovery) · [English proof](../papers/jain-three.en.md#recovery)

56、59 为充分数，129 在另一种要求下最小。 · The two constructions and the all-sector minimum impose different requirements.

[01 球面赝势与接触归一化](proofs/channels/01_球面赝势与接触归一化.md) · [02 逐体独立条件](proofs/channels/02_逐体独立条件.md) · [03 原算符等核与带电扇区](proofs/channels/03_原算符等核与带电扇区.md) · [04 闭壳唯一性与十体精简](proofs/channels/04_闭壳唯一性与十体精简.md) · [four-centers](proofs/sphere/four-centers.md) · [05 有限证书与磁通消元](proofs/channels/05_有限证书与磁通消元.md) · [06 重数矩阵的精确数据](proofs/channels/06_重数矩阵的精确数据.md) · [07 九体删行与闭壳恢复](proofs/channels/07_九体删行与闭壳恢复.md) · [复算 · Code](checks/channels/)

## III · Charged sectors and composite fermions in Jain parent models · Jain 母模型的带电激发与复合费米子构型

### B10

[正文 · 两层单激子所需的最高层号](../papers/02-charged.md#levelcost) · [Highest level needed by a single exciton](../papers/02-charged.en.md#levelcost) · [中文证明](../papers/02-charged.md#promotionproof) · [English proof](../papers/02-charged.en.md#promotionproof)

§10 为单激子层号下界。 · Section 10 proves the level ceiling for one promotion.

[README](proofs/filtration/README.md) · [03 双点最高支的单激子构造](proofs/filtration/03_双点最高支的单激子构造.md) · [04 双点读出的局部化与两支上界](proofs/filtration/04_双点读出的局部化与两支上界.md) · [05 单激子最高权的约化](proofs/filtration/05_单激子最高权的约化.md) · [06 角动量恒等式与中间尺寸](proofs/filtration/06_角动量恒等式与中间尺寸.md) · [10 单激子的最低最高层号](proofs/filtration/10_单激子的最低最高层号.md) · [复算说明](proofs/filtration/复算说明.md) · [复算 · Code](checks/filtration/)

### L01

[正文 · 3/7 单空穴的第四支](../papers/02-charged.md#fourth) · [Fourth single-hole branch at 3/7](../papers/02-charged.en.md#fourth) · [中文证明](../papers/02-charged.md#characters) · [English proof](../papers/02-charged.en.md#characters)

第 4 章的单射逐自旋成立。 · Apply chapter 4 separately to lowest-weight vectors at each spin.

[Jain37 qh1](proofs/hole/Jain37_qh1.md) · [four-centers](proofs/sphere/four-centers.md) · [复算 · Code](checks/hole/)

### L02

[正文 · 3/7 固定空穴数的计数](../papers/02-charged.md#many) · [Fixed-hole counts at 3/7](../papers/02-charged.en.md#many) · [中文证明](../papers/02-charged.md#holecharacters) · [English proof](../papers/02-charged.en.md#holecharacters)

固定空穴数后才取大尺寸。 · Fix the number of holes before taking the limit.

[answer23](proofs/holes/answer23.md) · [ratio](proofs/holes/ratio.md) · [descent](proofs/holes/descent.md) · [disk low](proofs/holes/disk_low.md) · [four-centers](proofs/sphere/four-centers.md) · [insertion](proofs/holes/insertion.md) · [separation](proofs/holes/separation.md) · [physical cf](proofs/holes/physical_cf.md) · [verification](proofs/holes/verification.md) · [复算 · Code](checks/holes/)

### L03

[正文 · 3/7 的单准粒子](../papers/02-charged.md#particle) · [One quasiparticle at 3/7](../papers/02-charged.en.md#particle) · [中文证明](../papers/02-charged.md#particleproof) · [English proof](../papers/02-charged.en.md#particleproof)

最低 CF 支的投影与零能条件分开。 · Separate nonvanishing of the trial from absence of zero modes.

[单准粒子零模与投影](proofs/particle/单准粒子零模与投影.md) · [four-centers](proofs/sphere/four-centers.md) · [复算 · Code](checks/particle/)

### L04

[正文 · 单准粒子试探态的谱权重](../papers/02-charged.md#spectral) · [Spectral weight of the quasiparticle trial state](../papers/02-charged.en.md#spectral) · [中文证明](../papers/02-charged.md#moments) · [English proof](../papers/02-charged.en.md#moments)

只采用第 1–6 节固定能窗数的结论。 · Sections 1–6 with a fixed number of energy windows.

[CF热力学谱权重定理](proofs/particle/CF热力学谱权重定理.md) · [CF谱支撑定理](proofs/particle/CF谱支撑定理.md) · [CF谱权重的逐尺寸逆幂下界](proofs/particle/CF谱权重的逐尺寸逆幂下界.md) · [角动量分块的变分界](proofs/particle/角动量分块的变分界.md) · [低能谱](proofs/particle/低能谱.md) · [跨尺寸范数与谱权重](proofs/particle/跨尺寸范数与谱权重.md) · [普通行系数的定量张成](proofs/particle/普通行系数的定量张成.md) · [复算 · Code](checks/particle/)

## IV · The locality cost of exact Landau-level projection · 完全投影与局域相互作用的代价

### M01

[正文 · 3/7 单空穴的逐项选态下界](../papers/03-schur.md#selectioncost) · [Frustration-free selection of a 3/7 hole](../papers/03-schur.en.md#selectioncost) · [中文证明](../papers/03-schur.md#commonslices) · [English proof](../papers/03-schur.en.md#commonslices)

定理 84 的最高层单洞情形及分色证明。 · Top branch of theorem 84 and the colored support argument.

[residue groups](proofs/support/residue_groups.md) · [mixed cut](proofs/support/mixed_cut.md) · [direct groups](proofs/support/direct_groups.md) · [filtered spin](proofs/support/filtered_spin.md) · [charged locality](proofs/support/charged_locality.md) · [locality bridge](proofs/support/locality_bridge.md) · [复算 · Code](checks/support/)

### M02

[正文 · 三条电子朗道能级的静态消元](../papers/03-schur.md#static) · [Static elimination from three electronic Landau levels](../papers/03-schur.en.md#static) · [中文证明](../papers/03-schur.md#threeranks) · [English proof](../papers/03-schur.en.md#threeranks)

§§2–6 定义物理投影并处理带电扇区。 · Physical projection and charged sectors, §§2–6.

[Jain37 Schur](proofs/schur/Jain37_Schur.md) · [复算 · Code](checks/schur/)

### M03

[正文 · 不可约项的远距谱宽](../papers/03-schur.md#persistent) · [Spectral width at large separation](../papers/03-schur.en.md#persistent) · [中文证明](../papers/03-schur.md#threeclusters) · [English proof](../papers/03-schur.en.md#threeclusters)

§§8–18 为固定体数的平面谱宽。 · Fixed-order planar spectral widths, §§8–18.

[Jain37 Schur](proofs/schur/Jain37_Schur.md) · [复算 · Code](checks/schur/)

### M04

[正文 · 闭壳静态算符的整体近似代价](../papers/03-schur.md#approximation) · [Global cost of approximating the static operator](../papers/03-schur.en.md#approximation) · [中文证明](../papers/03-schur.md#globalproof) · [English proof](../papers/03-schur.en.md#globalproof)

§§24–28 与 33–35 分别给出精确体数和整体近似误差。 · Exact order §§24–28, global error §§33–35.

[Jain37 Schur](proofs/schur/Jain37_Schur.md) · [复算 · Code](checks/schur/)

## V · Edge zero modes and entanglement ranks of Jain states · Jain 态的边缘零模与纠缠秩

### F08

[正文 · 三层的低阶粒子与轨道纠缠秩](../papers/05-edge.md#threecuts) · [Low particle and orbital ranks at 3/7](../papers/05-edge.en.md#threecuts) · [中文证明](../papers/05-edge.md#threeproof) · [English proof](../papers/05-edge.en.md#threeproof)

只需 edge 的 §§1–3 及 support 的引理 3、4。 · The stated sufficient window uses edge §§1–3 and support lemmas 3–4.

[edge](proofs/support/edge.md) · [support](proofs/support/support.md) · [groups](proofs/support/groups.md) · [复算 · Code](checks/support/)

## VI · Twist response, pinning and transport on the torus · 环面上的扭转响应、准空穴钉扎与输运

### I05

[正文 · 不同简并度给出相同平均陈数](../papers/04-torus.md#twists) · [Equal mean Chern response at different ranks](../papers/04-torus.en.md#twists) · [中文证明](../papers/04-torus.md#twistproof) · [English proof](../papers/04-torus.en.md#twistproof)

03 的过渡函数和 11 的最终维数合用。 · Use the transitions in 03 with the final rank from 11.

[03 扭转陈数与单空穴泵](proofs/torus/03_扭转陈数与单空穴泵.md) · [11 十二人起的完整闭壳定理](proofs/torus/11_十二人起的完整闭壳定理.md) · [复算 · Code](checks/torus/)

### I06

[正文 · 三层空穴的几何响应与不动分支](../papers/04-torus.md#pinned) · [Geometry and stationary modes of a pinned 3/7 hole](../papers/04-torus.en.md#pinned) · [中文证明](../papers/04-torus.md#vacancies) · [English proof](../papers/04-torus.en.md#vacancies)

03 的几何比值适用于指定子丛，05 的全核结果为下界。 · The ratio applies to a subbundle. The full pinned count is a lower bound.

[03 扭转陈数与单空穴泵](proofs/torus/03_扭转陈数与单空穴泵.md) · [05 三层完整空穴与额外分支](proofs/torus/05_三层完整空穴与额外分支.md) · [复算 · Code](checks/torus/)

## VII · Excess zero modes and gapless excitations at 3/7 · 3/7 母模型的额外零模与闭隙

### N01

[正文 · 三种环面接触模型的完整核](../papers/torus-three.md#seventyseven) · [Full kernels for three torus contact models](../papers/torus-three.en.md#seventyseven) · [中文证明](../papers/torus-three.md#ranks) · [English proof](../papers/torus-three.en.md#ranks)

11 为最终范围，01 至 10 的中间界只作证明输入。 · Section 11 sets the final range. Earlier thresholds are intermediate.

[01 环面局部模型与反例](proofs/torus/01_环面局部模型与反例.md) · [02 最密性](proofs/torus/02_最密性.md) · [04 五十六维子空间](proofs/torus/04_五十六维子空间.md) · [06 双重留数与三人全零分支](proofs/torus/06_双重留数与三人全零分支.md) · [07 多组三人重合的排除](proofs/torus/07_多组三人重合的排除.md) · [08 只剩三名自由电子](proofs/torus/08_只剩三名自由电子.md) · [09 全合并商恰为七维](proofs/torus/09_全合并商恰为七维.md) · [10 至多两组三人与七十维核](proofs/torus/10_至多两组三人与七十维核.md) · [11 十二人起的完整闭壳定理](proofs/torus/11_十二人起的完整闭壳定理.md) · [复算 · Code](checks/torus/)

### N02

[正文 · 三电子局域测量区分简并态](../papers/torus-three.md#distinguish) · [Three-electron local discrimination](../papers/torus-three.en.md#distinguish) · [中文证明](../papers/torus-three.md#distinctionproof) · [English proof](../papers/torus-three.en.md#distinctionproof)

28 给平移特征标，33 给三体测量。 · Translation characters in 28 and the three-particle test in 33.

[28 闭壳的局域矩阵与微扰](proofs/torus/28_闭壳的局域矩阵与微扰.md) · [29 有限接触检验与热力学判据](proofs/torus/29_有限接触检验与热力学判据.md) · [30 椭圆微分算符与无条件劈裂界](proofs/torus/30_椭圆微分算符与无条件劈裂界.md) · [32 十四人证书与四体可区分性](proofs/torus/32_十四人证书与四体可区分性.md) · [33 三体接触的常数劈裂](proofs/torus/33_三体接触的常数劈裂.md) · [复算 · Code](checks/torus/)

### N03

[正文 · 原模型的低能长波态](../papers/torus-three.md#waves) · [Long-wavelength low-energy states](../papers/torus-three.en.md#waves) · [中文证明](../papers/torus-three.md#density) · [English proof](../papers/torus-three.en.md#density)

39 先证范数下界，再估计能量。 · The norm estimate in 39 controls the variational denominator.

[39 长波密度激发与四次方上界](proofs/torus/39_长波密度激发与四次方上界.md) · [28 闭壳的局域矩阵与微扰](proofs/torus/28_闭壳的局域矩阵与微扰.md) · [29 有限接触检验与热力学判据](proofs/torus/29_有限接触检验与热力学判据.md) · [30 椭圆微分算符与无条件劈裂界](proofs/torus/30_椭圆微分算符与无条件劈裂界.md) · [复算 · Code](checks/torus/)

### N04

[正文 · 低能态数的下界](../papers/torus-three.md#counting) · [Low-energy multiplicity bound](../papers/torus-three.en.md#counting) · [中文证明](../papers/torus-three.md#multiplicity) · [English proof](../papers/torus-three.en.md#multiplicity)

55 在第 9 节回到固定人数的 LLL。 · Section 9 of 55 restores the electronic LLL at fixed particle number.

[55 四次能标下的指数多个低能态](proofs/torus/55_四次能标下的指数多个低能态.md) · [39 长波密度激发与四次方上界](proofs/torus/39_长波密度激发与四次方上界.md) · [30 椭圆微分算符与无条件劈裂界](proofs/torus/30_椭圆微分算符与无条件劈裂界.md) · [复算 · Code](checks/torus/)

### N05

[正文 · 十三体相对通道选出七维](../papers/torus-three.md#thirteen) · [A thirteen-body channel selects seven states](../papers/torus-three.en.md#thirteen) · [中文证明](../papers/torus-three.md#line) · [English proof](../papers/torus-three.en.md#line)

44 的系数行在整个十三人空间上定义。 · Section 44 defines a functional on the full thirteen-electron space.

[44 十三体单通道的精确选择](proofs/torus/44_十三体单通道的精确选择.md) · [32 十四人证书与四体可区分性](proofs/torus/32_十四人证书与四体可区分性.md) · [29 有限接触检验与热力学判据](proofs/torus/29_有限接触检验与热力学判据.md) · [复算 · Code](checks/torus/)

## Jain–Kamilla and one-factor HC · 两种投影与局域约束

[Guide · 投影导读](../JK.md) · [Exact local calculations · 局部复算](../checks/jk/README.md)

### JK01

**XI · 从 JK 到单幂硬核投影 · From JK to one-factor hard-core projection**

将投影行列式按不相交的配对展开。先在整数辅助幂上证明整除与归一化，再识别固定粒子数下的逐列投影极限。 Expand the projected determinant over disjoint pairs. Divisibility and normalization at integer auxiliary powers make the fixed-particle limit well defined.

[中文正文](../papers/jk-two.md#microscopic) · [中文证明](../papers/jk-two.md#projectionproof) · [Statement](../papers/jk-two.en.md#microscopic) · [Proof](../papers/jk-two.en.md#projectionproof)

### JK02

**XI · 逐点改变一个六体多重态选出曲线上各态 · Selecting each point by varying one six-body multiplet**

先在不固定总角动量的电子空间计数。六体振幅读数经物理内积转成最高权向量，再补齐整个磁多重态。 Count in the full electron space, including every angular momentum. Use the physical inner product to obtain the six-body highest weight from the amplitude functional, then complete its multiplet.

[中文正文](../papers/jk-two.md#parent) · [中文证明](../papers/jk-two.md#parentproof) · [Statement](../papers/jk-two.en.md#parent) · [Proof](../papers/jk-two.en.md#parentproof)

### JK03

**XI · 支撑相同的范围与六体最小性 · Common support and minimal body order**

比较固定窗口内的组内支撑，另行处理不同体数间的抵消。平面夹角用低体允许空间上的对偶度量。 Compare supports in a fixed relative window and treat cancellations between interaction orders separately. Evaluate the planar angle in the dual metric of the allowed space.

[中文正文](../papers/jk-two.md#support) · [中文证明](../papers/jk-two.md#supportproof) · [Statement](../papers/jk-two.en.md#support) · [Proof](../papers/jk-two.en.md#supportproof)

### JK04

**XI · 保持全部零模的最少赝势方向 · Minimum number of directions preserving every zero mode**

逐个体数压到已满足低体约束的子空间。用剩余约束的秩给出必要方向数，构造同秩的正项并核对所有磁通的核。 Restrict each order to the kernel of the preceding terms. Compare the required rank to the rank of an explicit positive list at each flux.

[中文正文](../papers/jk-two.md#reduction) · [中文证明](../papers/jk-two.md#reductionproof) · [Statement](../papers/jk-two.en.md#reduction) · [Proof](../papers/jk-two.en.md#reductionproof)

### JK05

**XI · 局域能量代价与指数正交 · Local energy cost and exponential orthogonality**

用两条六体条件的差商估计局域权重。另证短虚时的上界，以低能谱投影的概率控制重叠。 Use divided differences of the six-body functionals to estimate the local weight. Bound short imaginary time separately to control the low-energy probability and hence the overlap.

[中文正文](../papers/jk-two.md#orthogonality) · [中文证明](../papers/jk-two.md#energyproof) · [Statement](../papers/jk-two.en.md#orthogonality) · [Proof](../papers/jk-two.en.md#energyproof)

### JK06

**XI · 双 CF 激发的精确指数表示 · An exact exponential of double CF excitations**

把配对导数写成一次提升两人的算符。核对空层像、指数的终止及开壳的占据数归一化。 Replace a paired derivative by a simultaneous promotion of two particles. Track the empty-level image, termination of the exponential and the occupation-dependent normalization for open shells.

[中文正文](../papers/jk-two.md#pairs) · [中文证明](../papers/jk-two.md#pairproof) · [Statement](../papers/jk-two.en.md#pairs) · [Proof](../papers/jk-two.en.md#pairproof)

### JK07

**XI · 跨投影展开需要提升的 CF 人数 · CF promotions required across projections**

先给精确展开的次数上下界，再把允许有限比例升层的整个子空间与目标态比较。 Prove the upper and lower cutoffs for exact expansion, then compare the target to the full subspace with a restricted number of promotions.

[中文正文](../papers/jk-two.md#cost) · [中文证明](../papers/jk-two.md#costproof) · [Statement](../papers/jk-two.en.md#cost) · [Proof](../papers/jk-two.en.md#costproof)

### JK08

**XI · 电子密度波所需的 JK 激子数 · JK excitons required for an electronic density wave**

将密度算符的作用分解到激子空间，用低体接触和角动量降权检验排除更低阶的表示。 Decompose the density operator action by exciton number and use contacts and angular momentum lowering to rule out shorter representations.

[中文正文](../papers/jk-two.md#density) · [中文证明](../papers/jk-two.md#densityproof) · [Statement](../papers/jk-two.en.md#density) · [Proof](../papers/jk-two.en.md#densityproof)

### JK09

**III · 三种投影的准空穴计数 · Quasihole counting for three projection prescriptions**

同一电子磁通下分别求最高层留洞、两层留洞与全部局域零模的维数，再取固定空穴数的极限。 Count vacancies in the top level, vacancies in both levels and all local zero modes at a common flux. Compare the three dimensions at fixed hole number.

[中文正文](../papers/02-charged.md#fluxholes) · [中文证明](../papers/02-charged.md#fluxholesproof) · [Statement](../papers/02-charged.en.md#fluxholes) · [Proof](../papers/02-charged.en.md#fluxholesproof)

### JK10

**III · 完整准空穴空间的最大重叠 · Maximum overlap of complete quasihole spaces**

联合考察两套六体条件对局域振幅的约束。用两端的虚时估计控制两个正交投影之积的算符范数。 Combine the two six-body constraints on local amplitudes. A two-sided imaginary-time estimate controls the operator norm of the product of orthogonal projectors.

[中文正文](../papers/02-charged.md#kernelangles) · [中文证明](../papers/02-charged.md#kernelanglesproof) · [Statement](../papers/02-charged.en.md#kernelangles) · [Proof](../papers/02-charged.en.md#kernelanglesproof)

### JK11

**VI · 环面上三种投影的完整最密核 · Densest torus kernels for three projections**

先给任意电子解的维数上界。保留质心和扭转因子，证明各种子非零、满足局域约束，再由两条基本磁平移张满。 Bound the full electronic kernel. Keep the center-of-mass factors and twists to verify boundary conditions, local constraints and nonvanishing. Use both magnetic translations to saturate the bound.

[中文正文](../papers/04-torus.md#densest) · [中文证明](../papers/04-torus.md#seedproof) · [Statement](../papers/04-torus.en.md#densest) · [Proof](../papers/04-torus.en.md#seedproof)

### JK12

**XII · 3/7 的离散投影与连续路径 · Isolated projections and continuous paths at 3/7**

检查共享幂与私有幂给出的极点方程。再分开处理两份涡旋的位移和中间朗道能级截断。 Solve the pole conditions for shared and private powers. Analyze independent vortex displacements and intermediate Landau-level truncation separately.

[中文正文](../papers/jk-higher.md#vortexrules) · [中文证明](../papers/jk-higher.md#paths) · [Statement](../papers/jk-higher.en.md#vortexrules) · [Proof](../papers/jk-higher.en.md#paths)

### JK13

**XII · 3/7 三态共同核与单方向选态 · A common three-state kernel and one-channel selection at 3/7**

对三种投影同时构造允许空间，用合并和幂上限控制共同核，再在其上计算局域读数。 Construct allowed spaces for the three projections at once. Use clustering and individual degree bounds to control the common kernel, then evaluate the local selectors.

[中文正文](../papers/jk-higher.md#commonspan) · [中文证明](../papers/jk-higher.md#threebranches) · [Statement](../papers/jk-higher.en.md#commonspan) · [Proof](../papers/jk-higher.en.md#threebranches)

### JK14

**XII · 3/7 JK 的十体最小性 · Minimum order ten for JK at 3/7**

分别证明九体模型无法普遍唯一选态和十体构造足够。按模板核对九体包含，用十人接触及恢复证明唯一性。 Prove the obstruction at order nine separately from sufficiency at order ten. Test inclusion by marked templates and use ten-electron contacts and reconstruction for uniqueness.

[中文正文](../papers/jk-higher.md#minimumorder) · [中文证明](../papers/jk-higher.md#tenbody) · [Statement](../papers/jk-higher.en.md#minimumorder) · [Proof](../papers/jk-higher.en.md#tenbody)

### JK15

**XII · 3/7 两种投影的十体切换 · Switching two projections at 3/7 with ten-body terms**

先由三中心界递推四中心的六人、七人下界。用五中心条件排除闲置中心的极点，经配对计数得到共同核分解，再核对十体选态、低磁通和独立的六体夹角。 Bounds with three centers control clusters of six and seven particles at four centers. The five-center test excludes poles at unused centers. Pair counting enters the common-kernel proof. The ten-body selector, lower flux and the six-body angle are checked separately.

[中文正文](../papers/jk-higher.md#endpointswitch) · [中文证明](../papers/jk-higher.md#tenbody) · [Statement](../papers/jk-higher.en.md#endpointswitch) · [Proof](../papers/jk-higher.en.md#tenbody)

### JK16

**XII · 3/13 的连续九体母模型 · Continuous parents of order at most nine at 3/13**

分支追踪局域像的秩、读数和分母。从两条弧上的秩控制得到连续母模型，另行处理弧外的 HC。 Track ranks, local readings and denominators on each arc. Constant-rank estimates give continuous parents on the arcs. The HC construction is separate.

[中文正文](../papers/jk-higher.md#continuouscontrol) · [中文证明](../papers/jk-higher.md#arcparents) · [Statement](../papers/jk-higher.en.md#continuouscontrol) · [Proof](../papers/jk-higher.en.md#arcparents)

### JK17

**XII · 满层数与投影族的维数 · Filled levels and the dimension of the projection family**

比较同一条边上可用的零点和导数，取成对留数检验消极点条件，再用独立振幅读数检验射影维数。 Compare the available zeros and derivatives on one edge. Take paired residues to test pole cancellation and use independent amplitudes to determine the projective dimension.

[中文正文](../papers/jk-higher.md#regularity) · [中文证明](../papers/jk-higher.md#polecriterion) · [Statement](../papers/jk-higher.en.md#regularity) · [Proof](../papers/jk-higher.en.md#polecriterion)

### JK18

**XII · 4/9 的指数多竞争零模 · Exponentially many competing zero modes at 4/9**

先构造竞争空间并证明局域支撑包含，计数其独立方向，再用九人读数检验增加一档能排除的部分。 Construct a competing space, prove inclusion of its local support and count independent directions. A nine-particle probe tests which competitors are removed at the next relative angular momentum.

[中文正文](../papers/jk-higher.md#fourlevels) · [中文证明](../papers/jk-higher.md#nonagon) · [Statement](../papers/jk-higher.en.md#fourlevels) · [Proof](../papers/jk-higher.en.md#nonagon)

## Reading the technical files · 原始推导的阅读方式

各篇沿用本卷中的篇内编号。复算命令在同名 checks 子目录的可写副本运行，环境及哪些检查实际重跑见 [CHECKS](CHECKS.md)。原研究稿中关于旧版本、工作进度和独立复核的文字只描述编写时的状态。

Each volume keeps its internal numbering. Run the checks in a writable copy of its separate code directory. Historical progress notes refer to their own version.
