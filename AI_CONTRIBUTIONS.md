# Human and AI contributions · 人与 AI 的分工

prepared by Xiang-Jian Hou with advice from Ying-Hai Wu

Xiang-Jian Hou 提出研究问题并选择物理方向，讨论了复合费米子的构型、母模型的局域性和能谱的物理判据，参与了证明思路的讨论，检查和修改了部分推导与表述，并决定本辑的收录范围。上述致谢中 Ying-Hai Wu 的角色为提供建议。

ChatGPT 实质参与了数学构造与推导、备选路线和反例的探索、文献检索、程序实现、证明复查以及稿件的组织与撰写。第一篇涉及投影态参数族、维数上界、六体选择条件、固定截断下的最小性证明、四项精简与接触算符。第三篇涉及投影反演、额外零模构造及局域限制。第四篇涉及消元公式、电子簇分离和长程尾部估计。第十篇涉及 Laughlin 轨道切割的分拆上界、两种填充的等号证明和商环递推。

第一篇 A05 从 2/5 的五体局部空间问题出发。ChatGPT 参与了显式生成元的推导、向整个非负有效磁通的两层序列的推广及复算程序的编写。

按 Xiang-Jian Hou 提出的全序列推广要求，ChatGPT 参与了 A04、A06、A07 和带电扇区对一般 p 的推导与复算。B07 纳入本地双空穴工作稿中的可消极点构造和配对上界，以及早期 2/5 的 Jack 计算方法。本次整理补充了配对像内的独立性证明、有限尺寸的统一秩证书和小尺寸比较。第四篇明确指定了 p = 2 以外的接触模型，ChatGPT 参与推导分簇下界、四体兼容条件和奇偶谱宽极限，并编写相应检查程序。新增推导与证书仍属研究稿，未经独立审稿或全文形式化验证。

ChatGPT 参与 A09 的两层旋转平均构造、逐级重合阶估计和加磁通后的反例计算。三篇两层 Jain 研究稿分别进行了内部 AI 审查，修订涉及六体空间的磁通截断、带电扇区的起始尺寸、跨磁通假设和静态消元的谱宽界。复算范围见[核验说明](VERIFICATION.md)。

Xiang-Jian Hou 指出 A02 与 Regnault、Bernevig、Haldane 原猜想之间需要证明空间相等。此前针对版本 2dfbd9c 的本地内部审查稿已写出双向包含的思路和费米阶梯论证。A08 第 21 节整理并核对该论证。ChatGPT 参与了单组合并的维数上界、按最大配对数构造图多项式基、配对限制、根系数的符号抵消、任意组下界的推导和精确复算。独立计数指逻辑上不依赖 A02 的维数结论。上述审查和复算均属内部工作。

以上说明记录准备工作与贡献。各篇作者栏和 PDF 作者字段留空。分工进行的 AI 复查属于内部检查。具体证据见 [核验说明](VERIFICATION.md)。

Xiang-Jian Hou formulated research questions, directed the physical investigation, examined CF occupations and locality, reviewed parts of the derivations and selected the material. Ying-Hai Wu provided advice. ChatGPT contributed to the mathematical constructions and proofs, literature searches, computational checks, internal review and drafting. The preparation credit does not imply joint authorship or personal verification of every step. No independent human peer review is claimed.

For A05 in Paper I, ChatGPT contributed to the construction of explicit local generators, the extension from 2/5 to the two-level sequence including zero effective flux, and the arithmetic checks. For A06 and A07 this included reducing the interaction to selected multiplets and deriving the contact formulas. For Paper X it included the Jack coefficient restriction, the two saturation proofs, the quotient-ring recursion, and the exact checks. The AI reviews of these drafts are internal checks.

At Xiang-Jian Hou’s request, ChatGPT worked on the full-sequence versions of A04, A06, A07 and the charged sectors. B07 incorporates removable poles and pairing bounds from local two-hole notes and Jack methods from the earlier 2/5 calculations. This revision adds the proof of independence after taking pair residues, uniform finite-size rank certificates and small-shell comparisons. Paper IV specifies the contact model away from p = 2. ChatGPT also contributed to the cluster bounds, four-body compatibility argument, even and odd width limits and the verification programs. The new material remains a research draft without independent review or whole-paper formal verification.

ChatGPT contributed to the two-level rotation average in A09, the successive bounds on coincidence orders and the counterexample at higher flux. Separate internal AI reviews of the three Jain papers led to revisions on degree caps, minimum shell sizes, assumptions across fluxes and spectral-width bounds after elimination. See [Verification](VERIFICATION.md) for the scope of the checks.

Xiang-Jian Hou raised the missing space identification between A02 and the conjecture of Regnault, Bernevig and Haldane. An earlier local review of revision 2dfbd9c already sketched both inclusions and the fermionic staircase proof. Section 21 of A08 develops and checks that argument. ChatGPT contributed to the single-group upper bound, the graph basis indexed by maximum pair count, the restriction and root coefficient calculations, the sharp subset bounds and the exact checks. The independent count is logically independent of the dimension formula in A02. The review and computations are internal.

## Extensions and review · 扩展结果与复核

Xiang-Jian Hou 提出区分最低 CF 分支、全部两层构型和局域母模型的零模，要求检验额外零模在大体系中是否仍存在。ChatGPT 参与了球面配对与标记插值、角动量计数、粒子切割支撑、环面局域条件、投影与钉扎态张成的推导，以及双语写作和复算程序。第一至三篇相应补充了计数基准、相互作用假设和静态消元的适用范围。针对本批证明的反例检查和交叉复核由 AI 在项目内部进行。

Xiang-Jian Hou called for distinguishing the lowest CF branch from the full two-level image and the local zero modes, and for testing whether the excess survives at large size. ChatGPT contributed to the pairing and marked-point arguments, angular momentum counts, particle supports, local torus constraints, projection and spanning of pinned states, as well as the bilingual text and check programs. Papers I–IV clarify the reference counts, interaction hypotheses and scope of static elimination. The searches for counterexamples and cross-checks in this revision were internal AI reviews.

Xiang-Jian Hou 要求以可区分的物理后果组织正文，并逐项区分有限尺寸、热力学极限、固定路径和一般结论。ChatGPT 参与新增命题的构造、反例检查、复算、附录证明及中英文整理。此次复核收窄了环面升层和电荷输运的适用范围，区分了圆盘计数和单态纠缠秩，明确了产生能量尖点的外加耦合及闭隙上界适用的端点。复核记录属于内部检查。该轮稿件审查与后续的 Lean 形式化分开记录。

Xiang-Jian Hou requested a physics-led presentation with explicit distinctions between finite sizes and bulk limits, and between specific paths and general conclusions. ChatGPT contributed constructions, counterexample searches, computational checks, proof appendices and bilingual drafting. Internal review narrowed the torus promotion and transport statements, separated disk counts from the ranks of one state, and specified the added coupling for the cusp and the endpoints for the gap bounds. The subsequent Lean formalizations are recorded separately.

## Lean 4

ChatGPT 参与了 [28 项成果](lean/COVERAGE.md)的 Lean 证明编写、整理和公理检查。对照表逐项列出假设、物理对象和 Lean 声明，便于核对形式化范围。

ChatGPT contributed to writing, organizing and auditing the Lean proofs of [28 results](lean/COVERAGE.md). The coverage tables map the assumptions and physical objects to the corresponding Lean declarations.

## Three-level Jain results · 三层 Jain 结果

Xiang-Jian Hou 提出按物理问题比较两层与三层，要求区分精确零模、能谱及热力学结论。ChatGPT 参与三层模型、解析推导、有限矩阵证书、反例搜索、复算和本文编排。本轮由不同 ChatGPT 会话交叉检查，发现并替换了旧两电子收缩中的错误秩等式。技术附录保留替代论证与复算入口。各篇的详细检查范围见[内部审查](supplement/REVIEW.md)。

Xiang-Jian Hou requested a comparison organized around physical questions and separate claims for kernels, spectra and thermodynamic limits. ChatGPT contributed constructions, derivations, finite certificates, counterexample searches, reruns and writing. Internal ChatGPT checks found an incorrect rank equality in a two-particle contraction. The supplement supplies its replacement. These checks do not constitute independent peer review.

## 双语研究稿 · Bilingual manuscripts

按 Xiang-Jian Hou 的要求，正文先交代物理问题、模型、结论和适用范围，证明集中在附录。ChatGPT 参与双语改写、补证、翻译与内部交叉审读。复审中发现的命题修订和本轮重算范围见[逐篇记录](supplement/REVIEW.md)。

At Xiang-Jian Hou’s request, the main texts present the physical questions, models, results and limits of applicability. Proofs are collected in the appendices. ChatGPT assisted with revisions, completion of derivations, translation and internal cross-review. The [paper-by-paper record](supplement/REVIEW.md) identifies changes to the claims and the scope of the repeated calculations.

## JK01–JK18 · 投影与母模型 · Projection and parent Hamiltonians

Xiang-Jian Hou 提出比较 Jain–Kamilla 逐列投影、完全投影和单幂硬核投影，要求区分局域约束、波函数重叠、零模空间与能隙，并确定本专题范围。ChatGPT 参与数学构造、证明、计算复核、双语写作及分篇交叉审读。这里的交叉审读由不同 ChatGPT 会话完成。具体范围见[审查记录](supplement/REVIEW.md)。

Xiang-Jian Hou proposed comparing Jain–Kamilla columnwise projection, full projection and one-factor hard-core projection, specified the scope and requested separate treatment of local constraints, overlaps, zero modes and gaps. ChatGPT contributed to the constructions, proofs, computational checks and bilingual writing. Separate ChatGPT sessions performed the [internal cross-review](supplement/REVIEW.md).

[Overview](README.md)
