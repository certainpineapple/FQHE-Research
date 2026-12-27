# 任意最高层单洞纯态在投影前张满的充要条件

[第十一篇](distinct_rays.md)得到若干互异相干洞的精确点数判据。这里允许任意重根、任意相对系数。关键是对外侧各颜色的多项式作一个统一组合，把有标记的一次因子与内侧根式分开，代价只是某个较小颜色在标记点的二次零点。

## 1　结论

仍取 \(N=3m-1,\ F=7m-7\)。最高层单洞由非零 \(\eta\in H_{m+1}^*\) 给出，\(H_d\) 为二元 \(d\) 次式。令
\[
            \operatorname{Cat}_k(\eta):H_k\longrightarrow H_{m+1-k}^*,
                    \qquad U\longmapsto (V\mapsto\eta(UV)).
\]
未投影的最高层单洞 Slater 输入先乘全体电子的 \(\Delta_N^2\)。两侧都尚未投影时，取 \(N-k\) 人任意泛函后留下的内侧张成记为 \(\widetilde R_k(\eta)\)。内侧全试探空间记为
\[
 \mathcal T_k=\Delta_k^2\bigwedge^k
         \left(H_{m+2(N-k)-1}\otimes\operatorname{Sym}^2\bar U\right).
\]
反全纯因子按[第一篇](top_holes.md)处理。以下两个条件各自明确使用的是哪一侧的投影。

**定理 62。** 若 \(k\ge1\) 且
\[
                   m\ge M_0(k):=
          \max\!\left(4k+1,\ 2k(k+1)+\left\lceil\frac{2k+3}{7}\right\rceil\right),
                                                                         \tag{1}
\]
则
\[
      \boxed{\qquad
           \widetilde R_k(\eta)=\mathcal T_k
                \quad\Longleftrightarrow\quad
                     \operatorname{rank}\operatorname{Cat}_k(\eta)=k+1 .
                     \qquad}                                           \tag{2}
\]
若再有 \(m\ge12k+8\)，且式 (2) 的秩条件成立，则对全部 \(1\le l\le k\)，
\[
             R_l(\mathbb C\Psi_\eta)=R_l(C_{\rm top})
                               =R_l(C)=R_l(Z)=C_l(F)=W_l(F).           \tag{3}
\]
尤其只挖一个磁轨道时，\(k\le s\le m+1-k\) 即可推出式 (3)。原[定理 24](central_hole.md)和[定理 59](central_groups.md)在较小尺寸仍有其用处。式 (1) 是充分尺寸，没有给出最优值。

电子投影有核，式 (3) 不推出式 (2)。例子是只用一个点的相干单洞，\(k=2\) 时取值矩阵秩一，而[定理 57](fixed_divisor.md)给出完整的电子支撑。

## 2　秩条件的必要性

若有 \(0\ne P\in H_k\) 使 \(\eta(PH_{m+1-k})=0\)，把 \(P\) 分成一次式幂，重数和为 \(k\)。取一个坐标使这些点都有限。因同时在这些点消失到指定重数恰是被 \(P\) 整除，\(\eta\) 是各点前若干个 Taylor 取值的线性组合，每个点使用的项数不超过相应重数。

在内侧单人空间上，先取最高自旋商 \(M\)，再在 \(P\) 的每个根取上述重数所给的全部低阶 Taylor 系数，得到 \(k\) 个独立泛函。这里用的是连续的零至重数减一项，独立性来自最高自旋商满射及插值。它们的外积给出非零的 \(k\) 人泛函。

给定一般外侧电子坐标和反全纯颜色，内侧剩余每一列都是原来 \(\ker(\eta M)\) 中的一条行右乘同一个跨组平方 \(B\)。这个 \(B\) 在上述各点均非零，\(M\) 与乘全纯式相容。因此这 \(k\) 个 Taylor 系数在所有剩余列上满足同一个非零线性关系，即先按有限 Taylor 次数除以 \(B\) 再作用 \(\eta\) 得零。除去 \(\Delta_k^2\) 后，上段外积泛函消去所有这些切片。一般外侧坐标的取值已经张满对偶。故投影前严格缺失，这个论证没有令不同点碰撞后再使用可能消失的外积。

## 3　一个消去标记的一元恒等式

取整数 \(a\ge0\)，一般多项式 \(f(z)=\sum_{l=0}^a f_l z^l,\ f_0=1\)，另取变量 \(t\)。令
\[
                  V(z)=f(z)(1-tz)^\gamma,\qquad
                        H(t)=\sum_{l=0}^a f_l t^{a-l},
                         \qquad \gamma=-2/7 .
\]
记 \(V_j=[z^j]V\)。权重按 \(\mathrm{wt}\,t=1,\ \mathrm{wt}\,f_l=l\)，故 \(\mathrm{wt}\,V_j=j\)。对每个 \(d\ge0\)，
\[
               H(t)^2 t^d\ \in\ \mathbb C[V_1,\ldots,V_{2a+d}] .
                                                                         \tag{4}
\]
可以只用权重正好 \(2a+d\) 的单项式。空的变量表给常数。

**证明。** 把 \(V_1,\ldots,V_a,t\) 作新的多项式坐标，换元三角且对角为 1。在固定这前 \(a\) 个 \(V_j\) 时对 \(t\) 求导，记为 \(\mathcal D\)。因 \(\mathcal D V\) 的零至 \(a\) 次项全为零，且
\[
 \mathcal D V=(1-tz)^{\gamma-1}
            \left[(1-tz)\mathcal D f-\gamma z f\right],
\]
括号只能有 \(z^{a+1}\) 一项。在 \(z=1/t\) 代入，得
\[
 \mathcal D V=-\gamma H(t)z^{a+1}(1-tz)^{\gamma-1},
 \quad
 \mathcal D V_{a+1+b}
       =-\gamma(-1)^b\binom{\gamma-1}{b}t^b H(t) .                    \tag{5}
\]
所有显示的常数都非零。于是任何 \(\mathcal D\) 导数被 \(H\) 整除的多项式，都能写成
\[
               Q_0(V_1,\ldots,V_a)
                +\sum_{b\ge0} Q_b^*(V_1,\ldots,V_a) V_{a+1+b}.
\]
只需将其导数除以 \(H\) 后按 \(t^b\) 展开，利用式 (5) 逐项减去一个原函数，剩余不含 \(t\)。特别地，\(H^2t^d\) 的导数必被 \(H\) 整除。所有换元保持权重，选择相应权重部分就得式 (4)。此证明同样适用于 \(a=0\)。

## 4　将恒等式变成实际的外侧操作

给三色次数 \(a_0+a_1+a_2=k\)。现在用齐次二元式 \(f_l\in H_{a_l}\)，系数彼此独立，设 \(R=f_0 f_1 f_2\)。另有点 \(t\)，用 \(\ell_t\) 表示其消失一次式，采用旋量行列式归一化。记
\[
                 B_l=R^2 f_l\,\ell_t^{\mathbf1_{l=0}},
                   \qquad T=B_0B_1B_2=R^7\ell_t .
\]
方括号表示所有系数的线性张成。对 \(i\in\{1,2\}\)、整数 \(D\ge2a_i,\ D\ge1\)、任意点 \(w\)，有
\[
 \boxed{\quad
       \left(\prod_l f_l(w)^{7D-2\mathbf1_{l=i}}\right)
          f_i(t)^2 H_{D-2a_i}(t)
                            \ \subseteq\ \prod_l[B_l]^D .\quad}       \tag{6}
\]
左侧 \(H_{D-2a_i}(t)\) 表示可任选关于点 \(t\) 的该次二元式。关键是每一选项右侧的线性组合在所有 \(t\) 和所有内侧坐标上一致。

先选 \(w\) 为仿射图中用来作常数项的点，即取各内侧根 \(x\) 的一次式写成 \(1-xz\)，标记写成 \(1-tz\)。使 \(f_l(w)=1\)，则常数项全部为 1。于是
\[
                 B_i(z)T(z)^{-2/7}= f_i(z)(1-tz)^{-2/7}.
\]
在式 (4) 中令 \(a=a_i\)，此时 \(H(t)=\prod_{x\in X_i}(t-x)\)。左侧级数第 \(j\) 个系数是 \(B_i\) 与 \(T\) 的系数多项式，非恒定因子合计至多 \(j\) 个。每个 \(T\) 系数只需三色各一个 \(B_l\) 系数。由权重界，\(0\le d\le D-2a_i\) 时，式 (4) 每个单项式每色至多消耗 \(D\) 个 \(B_l\) 因子。用相应常数项补足至每色恰好 \(D\) 个。

解除归一化时，三色次数均为 \(7D\)，标记次数为 \(D\)。因 \(H(t)^2\) 已占第 \(i\) 色两次和点 \(t\) 的 \(2a_i\) 次，其余补齐因子恰为式 (6) 所示。更具体地，第一坐标为 1 的 \(t\) 上任选仿射次数 \(0,\ldots,D-2a_i\) 就对应全部齐次式。该式是多项式恒等式，从一般系数延拓到所有系数。再换坐标得到每个 \(w\)。当 \(a_i=0\) 时，标量 \(f_i(t)\) 与 \(f_i(w)\) 相同，仍补到 \(7D\)。


## 5　对孔泛函的秩作两次限制

有如下初等事实。若 \(U\subset H_n^*\) 为 \(c+1\) 维，\(c\le d\le n\)，那么对一般点 \(x\)，限制
\[
                           U\longrightarrow(\ell_x^{n-d}H_d)^*
\]
单射。取一组基，作用于 \(\ell_x^n\) 得到 \(c+1\) 个线性无关的一元多项式。它们的 Wronskian 不恒为零。事实上先换基使次数两两不同，最高项系数就是首系数的乘积与各次数 Vandermonde 的乘积，至多差符号。各函数在一般 \(x\) 的值及前 \(c\) 次导数联合可逆，对应的测试二元式全在 \(\ell_x^{n-d} H_d\) 中。

先对 \(U=\operatorname{im}\operatorname{Cat}_k(\eta)\) 使用此事实。式 (1) 保证 \(m+1-k-2\ge k\)。因此可转动坐标，使
\[
                  \lambda(B)=\eta(v^2 B),\qquad B\in H_{m-1},
                      \qquad \operatorname{Cat}_k(\lambda)\ \text{单射}.
                                                                         \tag{7}
\]
这是[物理洞对偶](top_holes.md)在第 0 色上的准确限制。这里直接采用根式 \(\ell_x=v-xu\) 和函数 \(\lambda(\prod_x\ell_x)\)。若用初等对称式的生成函数，则还带有[纯态稿式 (5)](central_hole.md)的坐标换元。投影前全试探空间旋转封闭，证明张满后可转回。

对 \(e\le k\)，\(\operatorname{Cat}_e(\lambda)\) 也单射。否则乘非零 \(k-e\) 次式即可得到更高档的非零核。若 \(e\le d\le m-1-e\)，对一般的 \(A\in H_{m-1-e-d}\) 有
\[
       H_d\longrightarrow H_e^*,\qquad
                 Q\longmapsto \big(V\mapsto\lambda(AQV)\big)
                    \quad\text{满射}.                                 \tag{8}
\]
确实对 \(\operatorname{im}\operatorname{Cat}_e(\lambda)\) 用上面的事实，当 \(A\) 为一个一般的一次式幂时已成立，故在一般 \(A\) 上成立。可将 \(A\) 取为互异的一般外侧点的一次式之积。满秩开条件与互异开条件可以同时满足。

## 6　对角块张满

沿用[第一篇第 4 节](top_holes.md)的投影前切片。固定内侧颜色人数 \(\mathbf a\)，外侧取 \(d_l=m-a_l-\mathbf1_{l=0}\) 人，\(j=N-k\)。仅讨论第 0 色缺一轨道的对角部分。第 \(i\) 色取 \(i=1,2\) 中 \(a_i\) 较小的一个，置
\[
               D=2k,\qquad e=a_0+2a_i\le k,\qquad d=D-2a_i\ge e .
\]
外侧各色先留 \(D\) 个坐标供式 (6) 操作，其余分别为 \(d'_l=d_l-D\)。令
\[
     A_l=R^2 f_l,\qquad A=\prod_{y\in Y'_0}\ell_y\in H_{d'_0},
               \qquad d'_0=m-1-e-d .
\]
在每色固定内外有序颜色表，提出内部 \(\Delta_k^2\prod_l\Delta(X_l)\) 和外侧非零标量。全部对角读数来自
\[
             \prod_l\prod_{y\in Y_l} A_l(y)
                       \ \lambda\!\left(f_0\prod_{y\in Y_0}\ell_y\right).
                                                                         \tag{9}
\]
这是将单洞泛函直接追加到第 0 色的点取值行列式得到的，见[第一篇](top_holes.md)。忽略只依赖人数的符号，预留坐标在 \(\lambda\) 的参数点 \(t\) 上恰给 \(\prod_l[B_l]^D\)。因为对一个外侧坐标作线性操作，就是取相应二元式的任一系数，且不同坐标可独立取系数。原有的外侧差幂可以先在一般互异坐标除去，随后取系数，见[跨组证明](charged_locality.md)。

由式 (6) 得到
\[
 \left(\prod_l f_l(w)^{7D-2\mathbf1_{l=i}}\right)
 \prod_l\prod_{y\in Y'_l}A_l(y)
                         \ \lambda\!\left(A Q f_0 f_i^2\right),
                  \qquad Q\in H_d .                                   \tag{10}
\]
固定一般的余下外坐标，式 (8) 可以独立给出 \([f_0 f_i^2]\) 的任意系数。这个选择可以依赖所有余下外坐标，但与内侧根无关。故随后可以让余下外坐标自由变化。式 (1) 保证 \(d'_l-k\ge k-a_l\)，按[跨组插值式 (13)](charged_locality.md)，其乘积张满 \(\prod_l[f_l]^{b_l}\)，其中
\[
      b_l=2(j-3D)+d'_l=7m-2-2k-a_l-\mathbf1_{l=0}-7D .
\]
综合这些操作，已经得到
\[
          \left(\prod_l[f_l]^{b_l}\right)
          \left[\prod_l f_l^{n_l}\right]\,[f_0 f_i^2],
                      \qquad n_l=7D-2\mathbf1_{l=i}.                  \tag{11}
\]
第二个方括号来自自由变化的同一个 \(w\)。此处不能将同点的各次幂直接按独立因子处理。

回忆[分色插值](mixed_cut.md)的一般形式。若 \(b_l\ge p_l k-a_l\)，则
\[
            \left(\prod_l[f_l]^{b_l}\right)
                    \left[\prod_l f_l^{p_l}\right]
                               =\prod_l[f_l]^{b_l+p_l}.               \tag{12}
\]
其中 \(p_l\ge0\)，零指数不需操作。对 \(p_l>0\) 的颜色，用 \(k+1\) 个不同点中的评价基，将每个单项式展开到至少 \(k+1-a_l\) 个不同点各出现 \(p_l\) 次。因为每一步只用尚未填满 \(p_l\) 次的点，若未达到目标，用掉的总次数最多为 \(p_l(k+1)-a_l-1\)。达到目标前总有至少 \(a_l+1\) 个可用点，正好够作评价基。三色总共遗漏至多 \(k\) 点，故每一项可提出至少一个所有颜色共同的点。这正是式 (12)。

式 (1) 给 \(7m\ge7D(k+1)+2k+3\)，故 \(b_l\ge n_l k-a_l\)。在式 (11) 先用一次式 (12)，再对指数为 \(1,2,0\) 的最后一个因子用一次，得到各色齐次上限
\[
                 b_l+n_l+\mathbf1_{l=0}+2\mathbf1_{l=i}
                                 =7m-2-2k-a_l .
\]
内侧根式首一化后，乘回同色差，每个全纯轨道上限为 \(7m-3-2k=m+2j-1\)，恰好张满对角块。若 \(i=2\)，最后三个指数按相应颜色交换。零人颜色按标量处理。

其余缺色只漏入 \(a_0\) 更大的块。由[从 \(a_0=k\) 向下消元](top_holes.md)，实际切片张满全部 \(\mathcal T_k\)。这些读数全都使用同一条纯态。至此式 (2) 得证。若 \(m\ge12k+8\)，由外侧单射把所有外侧泛函转到电子空间，内侧只取像。再用定理 19 和单洞全部支的上界，得到式 (3)。对更低人数可再收缩。
