# 完全投影 CF 的层数与升层人数

球面正向有效磁通 $m\ge0$，$p\ge1$，$P=p(N-1)$，$F=P+m$。$V_d$ 表示次数为 $d$ 的二元齐次多项式，即自旋 $d/2$。层号从零开始。以下先给出独立论证，再列出依赖本机旧稿的推论。

## 1. 单粒子投影的精确终点

固定一个电子，Jastrow 因子对它属于 $V_P$。单粒子轨道 $\phi$ 给出线性映射
$$
D_\phi:V_P\to V_F,\qquad f\mapsto\Pi_F(\phi f).
$$
$\Pi_F$ 为球面 LLL 正交投影。层 $\ell$ 是不可约表示 $V_{m+2\ell}$。由旋转等变性和 Clebsch–Gordan 分解，
$$
\operatorname{Hom}(V_P,V_F)\simeq V_P^*\otimes V_F
\simeq\bigoplus_{\ell=0}^{P}V_{m+2\ell}.
$$
每个分量只出现一次。对 $\ell\le P$，取最高权轨道 $\phi=u^{m+\ell}\bar v^\ell$ 和 $f=u^{P-\ell}v^\ell$。所得投影与 $u^F$ 的内积为球面上 $|u|^{2F}|v|^{2\ell}$ 的积分，严格为正。故各分量非零。对 $\ell>P$，目标中没有相应不可约表示。由 Schur 引理，
$$
\boxed{\bigoplus_{\ell=0}^{P}\Lambda_\ell
\xrightarrow[\phi\mapsto D_\phi]{\sim}\operatorname{Hom}(V_P,V_F),\qquad
D_{\Lambda_\ell}=0\quad(\ell>P).}
$$
任意前 $b$ 层对应右边前 $\min(b,P+1)$ 个自旋分量。多体投影是在 $\Delta_N^p\in V_P^{\otimes N}$ 上逐列施行这些映射并对行作交替和。一行已为零时，其他高层粒子不能补救。单粒子同构不推出多体单射。

## 2. 任意基准层数的降粒子数公式

令 $E_b$ 为前 $b$ 层的行空间。对 $0\le a\le N$，定义 $\mathcal F^{(b)}_a$ 为至多 $a$ 名 CF 离开前 $b$ 层的投影像的线性张成。定义
$$
K^{(b)}_a=\operatorname{span}\{(\lambda_1\otimes\cdots\otimes\lambda_a\otimes
  \operatorname{Alt}(D_1\otimes\cdots\otimes D_{N-a}))\Delta_N^p:
  \lambda_i\in V_P^*,\ D_i\in E_b\}.
$$
Alt 对剩余行的排列取带符号和。$K_a$ 是剩余 $N-a$ 个电子的空间，仍用原来的 $P,F$。令 $\mathsf S_p$ 为偶 $p$ 取反对称化、奇 $p$ 取对称化。则
$$
\boxed{\mathcal F^{(b)}_a=\mathsf S_p(V_F^{\otimes a}\otimes K^{(b)}_a).}
$$
证明。每一任意行是秩一映射 $v\lambda$ 的线性组合。按任意行落在哪些电子列展开行列式，交换列时行列式给负号，$\Delta^p$ 给 $(-1)^p$，得到右边。反过来每一秩一映射均由第 1 节的有限个层实现。任意行也可取为普通行，故计数是“至多”。

$\lambda_i$ 可用 $P+1$ 个互异点的取值泛函张成。令 $t_1,\ldots,t_a$ 为互异点，$Q(z)=\prod_i(z-t_i)$。按 Vandermonde 因子分组，
$$
\Delta_N(t,z)^p=\Delta_a(t)^p\Delta_{N-a}(z)^p\prod_{j=1}^{N-a}Q(z_j)^p.
$$
故 $K_a$ 由较少电子的投影行列式张成，输入为 $\Delta_{N-a}^p$，每行改为 $D_i\circ M_{Q^p}$，其中 $M$ 表示先乘多项式。点重合时原输入为零。这里不能直接把它换成较小尺寸的全部普通 CF 空间。

## 3. 有理特殊行的物理实现

取 $b=2$，简写 $\mathcal F_a$。若一个行列式线性组合每项只有 $a$ 行允许有理系数，其余行属于 $E_2$，且最终波函数为每变量次数不超过 $F$ 的多项式，则该态属于 $\mathcal F_a$。

证明。对有理函数取无穷远 Laurent 展开的 $z^0,\ldots,z^F$ 项，记线性算符为 $R_F$。它在 $V_F$ 的仿射表示上是恒等。对最终波函数作用 $R_F^{\otimes N}$，按列展开，
$$
\Psi=R_F^{\otimes N}\Psi
=\sum_\sigma\operatorname{sgn}(\sigma)
\left(\bigotimes_i R_F D_{\sigma(i)}\right)\Delta_N^p
$$
（线性组合逐项相加）。普通行不变，特殊行变为 $V_P\to V_F$ 的线性映射，由第 1 节实现。这里先在总和上使用多项式性，再按线性拆开，不要求有极点的单项分别为物理态。

对 Paper II (B.42)，取辅助变量系数后各项都有 $a$ 条特殊行。其余行 $D=A+B\partial$ 来自 (B.3) 的 $E_{m-a}(P+a)$，右复合次数 $a$ 的首一 $Q$ 后变为
$$
D\circ M_Q=(AQ+BQ')+BQ\partial,\qquad
[z^{m+1}](AQ+BQ')=(-(P+a)+a)[z^{m-a+2}]B=-P[z^{m+2}](BQ).
$$
故仍为普通两层行，取辅助系数也保持此性质。由 (B.43) 的消极点及次数结论，
$$
\boxed{\Psi_T\in\mathcal F_{|T|}.}
$$
该结论只给升层人数上界。第 1 节的有限层终点不表示只需第三层。

## 4. 结合旧稿得到的计数后果

以下以本机 FQHE-Research/papers/02-charged/zh.tex 与 outputs/Jain_hierarchy/Jain_hierarchy.md 的引述结果为前提，未重审全部证明。

令 $h=2m+4-N$，$s=N-m-4\ge0$，$Z$ 为六体零模空间，$W$ 为全部局部条件的零模空间。由 Paper II (B.44) 的独立族，对 $0\le a\le h$ 且 $s\ge h$，
$$
\dim(Z\cap\mathcal F_a)\ge
\sum_{j=0}^a\binom{s}{j}\binom{N+h-2j}{h-j}.
$$
由 Jain_hierarchy (113),(135)，固定 $h$ 且 $s\ge S(h)$ 时 $Z=W$，总维数将上式的上限改成 $h$、首个二项式改成 $\binom{s+j-1}j$。由于两种二项式对固定 $j$ 最高次相同，
$$
0\le\dim Z-\dim(Z\cap\mathcal F_h)
\le\sum_{j=2}^h\left[\binom{s+j-1}j-\binom sj\right]\binom{N+h-2j}{h-j}=O_h(N^{h-1}).
$$
总维数为 $\Theta_h(N^h)$。更一般地，
$$
\liminf_{N\to\infty}\frac{\dim(Z\cap\mathcal F_a)}{\dim Z}
\ge\frac{\sum_{j=0}^a\binom hj2^{-j}}{(3/2)^h}.
$$
这是累计覆盖比例下界，不能相减当成各级的精确重数。$a=h$ 时极限为 1。

- 单洞 $N=2n+1,\ n\ge4$。普通态加单点态已有 $2n+2+n-2=3n$ 维，由 B03 即为全核。
- 双洞 $N=2n,\ n\ge8$。Paper II (B.52)–(B.57) 的加强双点族给出 $\binom{2n+2}2+2n(n-3)+\binom{n-2}2$ 维，恰为 B07 全核。因此 $Z\subseteq\mathcal F_2$。单激子累计覆盖至少 $\binom{2n+2}2+2n(n-3)$ 维，渐近比例至少 $8/9$。尚无反向不等式。
- 八电子 $p=2$ 的反例。由 Jain_hierarchy (96)，$W$ 的 54 维均可用至多一名 CF 升到第三层得到，而 (114) 的二标记项维数为 1。因此标记分次并非最低升层人数分次。原六体核还含 $W$ 之外的 6 维，不能混用。

## 5. 检验与下一步

check.py 按磁权位移分块，展开 $(u+w v)^{m+\ell}(\bar v-w\bar u)^\ell$ 并用球面投影的下降阶乘计算整数矩阵，每块省略非零归一化。只检验第 1 节的有限样本及计数算术。八电子旧脚本检验独立性下界，不能独立证明所有上界。

对双洞，下一步取 Paper II (B.50) 的双点读出，计算它在 $W\cap\mathcal F_1$ 上的秩。该读出已知消去单点构造，但对任意高层单激子不能照搬。八电子例子说明它在这个交上可能非零。第 2 节允许用取值后的普通行和一条任意电子轨道直接测试，无须指定高层截断。
