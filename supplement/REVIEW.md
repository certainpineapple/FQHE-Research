# 内部红队审查记录 · Internal review

[导读 · Overview](../README.md) · [逐项证明 · Proof index](README.md) · [复算 · Checks](CHECKS.md) · [中文合订本](../pdf/FQHE-zh.pdf) · [English volume](../pdf/FQHE-en.pdf)

## 十篇双语稿的交叉复审 · Cross-review of the ten manuscripts

十篇都经过两轮内部审读。第一轮从物理命题反查假设、证明和有限计算的输入，改稿后换人复查。下表给出影响结论或读法的改动。读者可从[成果索引](../RESULTS.md)按编号进入双语命题和相应证明。两种合订本的前十页也可按编号跳转。

The first internal review traced the physical claims back to their assumptions, arguments and finite inputs. A second reader checked the revisions. The table records what changed and where the scope matters. The [result index](../RESULTS.md) links to both languages. The opening ten pages of each collected volume link to the proofs by result ID.

| 篇 | 复查与处理 | Findings and revisions |
|---|---|---|
| I | 五体障碍要求相同体数的各组作用相同，且目标态为本征态。四粒子闭壳单列。六体 M = 33 从六粒子起有目标态的分量。 | Stated the uniformity and eigenstate hypotheses in the five-body obstruction. Separated the four-particle shell and the occupied direction at M = 33 for N ≥ 6. |
| II | 分开十二人 140 次的三个候选空间。十三人 162 次时 324 < 325，另用三组合并后的单幂上限排除。复核 K05 的 39 阶子式。 | Distinguished the three spaces at degree 140 for twelve particles. The highest-weight bound fails at degree 162 for thirteen particles. Three fused triples give an independent degree contradiction. Checked the order-39 minor for K05. |
| III | G02 在上层删轨空间的商中计数。L02 给出分组次序、次数估计及四个矩阵，重算的列数与秩均为 32、59、165、32。固定超额的阈值可随超额变化。L04 没有给出可用的数值重叠上限。 | G02 counts the increment from lower-level deletions in a quotient. L02 gives the order of the reductions and the degree estimates. All four matrices had full column rank on recomputation. The threshold depends on the fixed excess. L04 gives no practical numerical overlap bound. |
| IV | M02 的三层物理解读取非负有效磁通。负一的边界只作代数维数计算。M03 复算的 0.006956899 是远距离不可约项的谱宽见证。M04 比较整个最低朗道能级空间的算符范数。 | The three-level interpretation requires nonnegative effective flux. The boundary at −1 is algebraic. The recalculated difference 0.006956899 witnesses spectral width in M03. M04 uses the operator norm on the whole lowest Landau level. |
| V | F08 分列输入的轨道限制与输出秩。补全九人系数抽取，重算两个九阶行列式。局域探测先归一化所加轨道，再收缩以保留最小体数。 | Separated orbital cut conditions from rank conclusions. Expanded the nine-particle coefficient extraction and checked both order-nine determinants. Normalization and contraction track the order of a local probe. |
| VI | 七维与 77 维可有相同平均陈响应。普通钉扎允许不动零模，单独解释 e/7 的平均泵送要求隔离移动支。 | Distinguished mean Chern response from local distinguishability. Stationary zero modes survive ordinary pinning. An averaged e/7 pump for the moving branch requires its isolation. |
| VII | 重核 (A.10) 的两层筛选、193 次的投影和 92 阶矩阵的列约定。第一正能量在完整 77 维核以上。十三体选择七维仍留下体能隙问题。 | Checked the two filters in (A.10), the degree-193 projection and column conventions in the order-92 matrix. The first positive energy lies above all 77 zero modes. Selecting seven states leaves the bulk gap open. |
| VIII | 区分指定闭壳的精确零模、每粒子能量趋零的序列以及低体核上的局域信号下界。 | Distinguished exact zero modes at the specified shell, sequences with vanishing energy per particle and the lower bound for the local signal on the low-order kernel. |
| IX | 六体配对端点的上界覆盖球面和固定形状环面。零参数端点只给出固定形状环面的界。两者都没有确定物理 Jain 点或三体 Gaffnian 的能隙。 | The pairing endpoint covers the sphere and fixed-shape tori. The zero-parameter result concerns fixed-shape tori only. The physical Jain and three-body Gaffnian gaps remain open here. |
| X | 区分切口空间和约化态的支撑。切口空间非空时支撑仍可为零。独立湮灭条件在模去低体数条件后计数。 | Distinguished the cut Hilbert space from the support, which can vanish in a nonempty sector. Independent annihilation conditions are counted modulo those of lower order. |

**本轮范围。** 双语稿按原有 76 个编号索引。20 份单篇从各自的 TeX 编译。抽取两种语言的 1,934 对行间公式，核对标签和数学内容，并回读换行及本地化文字引起的差异。这项比对不能验证推导的正确性。审查覆盖十篇，有限证书择项重算。下文所列 12,943 阶等大规模重建属于上一轮。本轮没有逐条独立重证 76 项。审查时 Lean 覆盖 A01–A04、B01。其后扩展到 [15 项](../lean/COVERAGE.md)。稿件未经外部同行评议。

**Scope.** Both editions use the same 76 result IDs. Each of the 20 TeX sources was compiled separately. We compared 1,934 pairs of displayed formulas and inspected apparent differences in line breaking and translated text. This tests consistency across editions. Internal review covered all ten papers and repeated selected finite checks. The earlier rebuild below includes the large order-12,943 calculation. This round did not independently reprove all 76 results. Lean coverage at the time of review comprised A01–A04 and B01. It has since expanded to [15 results](../lean/COVERAGE.md). The manuscripts have yet to undergo external peer review.

## 上一轮的 22 项技术审查 · Earlier review of the 22 additions

新增 22 项有两轮内部审查。第一轮从证明的必要假设、潜在反例、共用引理和矩阵来源入手。第二轮逐篇比对 II–VII 新增的中英文命题、公式和适用范围。此后从源码重建上次列为待核的矩阵，范围见下表。修订后的稿件没有经过外部同行评议。原有 54 项没有在该轮逐条重审，原有五项 [Lean 覆盖](../lean/COVERAGE.md) 保持不变。

**Earlier local review.** Internal reviewers examined the arguments and selected finite certificates, then compared the new statements and reductions across the two languages. The subsequent source rebuild covers the previously outstanding finite checks listed below. No external peer review or additional Lean coverage is claimed. The 54 earlier results were not all reaudited.

### 影响多篇的更正 · Shared correction

旧的两电子、四中心 Laurent 系数检验取错了最低位移。两行的最小位移之和是 −3。取 −4 才得到原先声称相等的两个秩。纠正后两秩为 **9 和 10**，原排除不成立。投影态的存在性不能补上这个维数上界。

修订版在十二、十三人已知局部界上做[十四人补全](proofs/sphere/four-centers.md)。192 次的三列满秩。193 次的 11 列中至少排除 8 个方向，剩余空间由三列微分行列式张成。衰减条件再排除这三列。[整数程序](checks/sphere/audit_direct.py) 从两份交替行列式直接求值。三中心、四中心所选子式模 65521 分别为 48540、1072。上游局部秩的证书与这两个子式是不同的核验任务。

该修订适用于 [K01](README.md#k01)、[K05](README.md#k05)、[L02](README.md#l02)、[L03](README.md#l03)。较弱的局部条件先各自恢复共用输入，再调用引理。K05 已去掉原来的比例推断。L01 只对十一人指定总角动量最低权空间使用单射。旧程序中复现错误的诊断只作历史对照。

The old two-electron Laurent test used −4 in place of −3. Its two corrected ranks are 9 and 10. The replacement uses a fourteen-electron completion, with prerequisites established separately for the weaker models. Direct evaluation of the simultaneous triple restrictions gives the two nonzero residues above. This test alone does not certify the upstream dimensions.

### 上轮证据与边界 · Earlier checks by result

| 结果 | 上轮审读或重算 | 仍需区分的范围与剩余工作 |
|---|---|---|
| [K01](README.md#k01) | 重做 21 步局部秩。十二人 140 次从 188924 行降至 29 个候选方向，剩余核为零。92 阶矩阵与存表 8464 项逐项相同，行列式模 65521 为 57546。十四人 192、193 次的核上界分别为 0、3。 | 九人边界单独检验。十四人排除另用三个整数行。 |
| [K02](README.md#k02) | 重编并检查九体障碍的见证、递推以及十体截止的三个子式。 | 最小体数的结论保留正文规定的旋转标量、局域截止和壳层量词。 |
| [K03](README.md#k03) | 六体程序默认 13 项全过，含竞争态与检测器。 | p 是实际 Jastrow 指数，p ≥ 3。未跑可选的冗余检查。 |
| [K04](README.md#k04) | 核对 25 × 8150 条整数等式、基本证书、39 与 48 的截止和十二人反例。 | 玻色 3/4 的必要性只在覆盖所有闭壳的指定切片族内成立。 |
| [K05](README.md#k05) | 从源码和指定取样标签生成全部 18 份数据，核对行表、导数、范数、分块、闭壳及 restore、restore6 的恢复。NPZ 逐数组、gzip 解压后比较，全部一致。 | 56、59 为充分实现。129 的最小性附带全粒子数保核要求。公共秩输入来自 K01 同次计算。 |
| [B10](README.md#b10) | 重建 n = 12 至 29 两组共 36 个中段证书，全部逐字节相同。重建两个矩阵铅笔、上下界子式和角动量系数，67 个节点上的 561 行恒等式通过。 | 张满单激子累计空间所需的最小最高层号。适用 n ≥ 12。没有将旧稿小尺寸旁支算入本项。 |
| [L01](README.md#l01) | 默认 28 步中，11 步为共用源码的同次计算，另运行 17 步。重建 366 × 261 矩阵、两档核上界、十四人补全、构型自旋及额外相干方向。 | 最低权子空间的单射按自旋使用。额外多重态来自具体线性组合。 |
| [L02](README.md#l02) | 双、三空穴边缘表重算至超额 7。三空穴 0 至 13 档重建完毕，末档 88119 列，模秩 87336，模核 783。两组衰减检验的 23、60 列均无核。 | 固定空穴数后取大体系。模核维数给出特征零上界，等号还用解析构造。一般空穴数只取已证首项。 |
| [L03](README.md#l03) | 复核单准粒子小档、两个放宽系统的满列秩与共用引理。 | m = 3 的十体单项仍有 1378 态。该单项无核从 m = 4 开始。 |
| [L04](README.md#l04) | 核对反演后的范数幂次、递推首项 745344 和九阶子式余数 29112。 | 结论排除固定有限条谱线耗尽权重。没有给出实用的最大重叠数值上界。 |
| [M01](README.md#m01) | 按 --all 从递推重算八人的 40 × 41 和十人的 246 × 261 两张表。65846 个元素与给定表逐项相同。另核对分组、读出与留数。 | 逐项零能假设不可删。 |
| [M02](README.md#m02) · [M03](README.md#m03) · [M04](README.md#m04) | 运行静态消元验证套件，复核核与投影像、远距谱宽和算符范数下界中的正余量。 | 静态核结论不确定激发谱。近似误差在整个电子 LLL 上度量，固定 k ≥ 2，二体投影本征值取 1。 |
| [F08](README.md#f08) | 重算五档计数，补齐两侧颜色、列序和按磁量子数切块的约定。 | 保留两侧粒子数及轨道切口条件。未推广到任意切口或实空间谱。 |
| [I05](README.md#i05) · [I06](README.md#i06) | 对照扭转过渡函数、钉扎条件和两种参数环面，检查普通像及额外不动零模。 | 秩 7、77 的丛有相同平均扭转响应。单独解释最高层平均泵还需隔离该丛。 |
| [N01](README.md#n01) | 共用 21 步秩重建后，环面另做 12 项检查，含 critical95 和 derivative_jet。四张导数矩阵在本轮从头生成，九人矩阵为 4110 × 189，原秩 168。 | 三个指定模型，n ≥ 4。有限矩阵用于局部引理，任意环面形状和扭转的结论还依赖全局归约。 |
| [N02](README.md#n02) | 独立重编检验十一、十四人局部关系和 14403 阶方阵。重算测量秩。 | 区分支间的常数信号、支内差异和跨支矩阵元。固定物理盘、体数、形状与磁长。 |
| [N03](README.md#n03) · [N04](README.md#n04) | 审读长波试探态、与全核的正交性、固定人数投影、计数窗口及能量单位。 | 相对完整 77 维核的第一正能量上界。十体与九加十体为 C/N²，逐阶模型为 C/N。低能计数只对前两者。 |
| [N05](README.md#n05) | 重建 12943 阶方阵及补列关系。补全十三体行在整个电子空间中的定义与非零检验。 | 固定形状、充分大体系。恢复七维零模后是否存在一致正能隙仍开放。 |

### 重建方法与剩余边界 · Rebuild scope

[复算入口](CHECKS.md)列出各目录的命令。[现行局部秩日志](checks/holes/rebuild_q7.log)对应同一份从头生成的输入。球面、环面、单空穴和多空穴证明共用若干矩阵。复用前按字节核对相应源码、取样表和生成结果，各分支另跑独有步骤。此前的[旧版记录](checks/holes/historical_22.log)只供追溯，其中旧 pair 秩等式已经撤回。

The 21-step local rank run regenerated the shared matrices once from matching sources. All 8,464 entries in the order-92 matrix agree with the supplied table. The torus branch passed 12 further checks. In a clean directory K05 regenerated all 18 data files, including the exceptional recovery checks. For B10 both sets of 18 sizes agree byte for byte. All 14 three-hole matrices were regenerated. The last has 88,119 columns and rank 87,336 modulo 65,521. M01 was checked entry by entry.

本次重建检验指定算法和证明之间的有限计算。模秩给出特征零秩的下界，独立的维数上界、构造、解析延拓或极限估计仍由正文和技术卷给出。本轮没有用第二套独立算法复证全部推导，尚未经外部审稿，也没有新增 Lean 证明。修正模型的体能隙仍然开放。

These computations verify finite inputs to the analytical arguments. A modular rank supplies a lower bound on rank in characteristic zero. The other direction, general size reductions and thermodynamic estimates require the mathematical proofs. No independent proof by a second algorithm, external peer review or new formal verification is claimed.
