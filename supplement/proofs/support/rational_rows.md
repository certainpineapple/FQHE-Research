# 只用微分行构造额外态

本篇给出一条独立的超额下界。它不使用十体核的上界、稳定计数或分工 02 的插入公式。单点恒等式与[行替换证明](charged_locality.md)同源，这里把特殊点移到有限位置，并证明多个不同位置的独立性。另一个多点构造只允许简单极点，适用于空穴数随体系增长时。

## 1　结果

令 \(N=3m-h,\ F=7m-2h-5,\ h\ge1,\ m\ge2h+6\)。记 \(C=C_{m,h},\ \mathcal J=W_N(F)\)，其中 \(C\) 是普通三层像。取整数 \(0\le b\le n\)，满足
\[
                   m\ge 2h+5(n+b)+6 .                                \tag{1}
\]

**定理 31。** 有
\[
 \boxed{\begin{split}
   \dim(\mathcal J/C)\ \ge\
     b\binom{3m-2}{h-1}
        +\sum_{r=1}^{\min(n,\lfloor h/2\rfloor)}
                        \binom nr\binom{3m-3r}{h-2r}.
 \end{split}}                                                         \tag{2}
\]
\(\mathcal J\) 内的向量自动通过十人 95 次的旋转平均检验。只要另有 \(m\ge12k+2h+6\)，[最高层洞定理](top_holes.md)保证任何保留最高层全体 \(h\) 洞的局部正矩阵，在最高体数为 \(k\) 且逐项零能时，都保留式 (2) 中的所有方向。以下仍以 \(B=Z_{m,h}\cap\ker\mathsf H\) 表示在十体核内保留的空间。

* 取 \(b=n=\lfloor(m-2h-6)/10\rfloor\)，先只用第一项就有
\[
 \frac{\dim B}{\dim C}\ge
        1+\left\lfloor\frac{m-2h-6}{10}\right\rfloor
                  \frac{h(3m-h)}{3m(3m-1)} .                          \tag{3}
\]
对固定 \(h\) 得下极限至少为 \(1+h/30\)。这一部分只需第 2、3 节。
* 取 \(b=0,\ n=\min(\lfloor(m-2h-6)/5\rfloor,\lfloor h/4\rfloor)\)，得到
\[
                  \frac{\dim B}{\dim C}
                        \ge \left(1+\frac{h^2}{54m^2}\right)^n .       \tag{4}
\]
空穴比 \(h/m\) 保持在 \((0,1/2)\) 的任意闭子区间时，式 (4) 给出指数增长。对 \(h\) 固定或 \(m\ge3h+4\) 的区域，[定理 30](uniform_insertion.md)给出了另一条更强的计数方法。

## 2　由含极点的形式行判定线性无关性

令 \(T=2(N-1),\ \mu=F-T=m-3\)。用 \(U\) 表示普通的 \(3m\) 维行空间。它由
\[
               D=a_0(z)+a_1(z)\partial+a_2(z)\partial^2
\]
中系数为多项式、把 \(V_T\) 送入 \(V_F\) 的全体行组成。这是[线性磁通引理式 (3)](linear_cap.md)的单行刻画。以下 \(\sigma_i(D)=a_i\) 指导数置于右边的第 \(i\) 个系数。仍写 \(J_N\) 为对各电子作用行列式于 \(\Delta_N^2\) 的映射，允许行有有理系数。

固定 \(n\) 个互异有限点。前 \(b\) 个点允许行的三个系数有至多二阶极点，其余点只允许至多一阶。还要求对 \(\deg f\le T\)，\(Df\) 在无穷远增长至多 \(F\) 次。记这个有理行空间为 \(\widetilde U\)，设
\[
               Q(z)=\prod_{\alpha=1}^n
                 (z-p_\alpha)^{1+\mathbf1_{\alpha\le b}} .
\]
左乘 \(Q\) 把 \(\widetilde U\) 单射到磁通 \(F'=F+n+b\) 的物理行空间。相应参数为 \(m'=m+n+b,\ H'=h+3(n+b)\)。式 (1) 正是 \(m'\ge2H'+6\)，故[普通分组引理](charged_locality.md)给 \(J_N\) 在放大行表的整个外幂单射。又有
\[
 J_N((QD_1)\wedge\cdots\wedge(QD_N))
           =\left(\prod_{i=1}^N Q(z_i)\right)J_N(D_1\wedge\cdots\wedge D_N).
\]
故 \(J_N\) 在 \(\bigwedge^N\widetilde U\) 上单射。于是只须在形式外积内证明新向量模 \(\bigwedge^N U\) 的独立性。

若某个形式外积的电子像没有有限极点，则它属于 \(\mathcal J\)。无穷远上限给球面截断，在避开所有极点的一个共同中心作 Taylor 展开，每个齐次分量只用有限个多项式行。再平移回去即得 \(D_N\) 归属。这里用在**原磁通**下正则的电子像。放大磁通只为判定有理行的可辨认性。

## 3　各点分别作一次双极点替换

在其中一个允许二阶极点的位置 \(p\)，写 \(f_p(z)=(z-p)^{-1}\)。对普通行定义
\[
 \alpha_p(D)=a_2(p),\quad x_p(D)=a_1(p)-2a_2'(p),\quad
                   y_p(D)=a_0(p)-a_1'(p)+a_2''(p).
\]
在 \(\alpha_p(D)=0\) 的行上取
\[
 Z_p(D)=D\circ f_p,\qquad
 R_p(D)=Z_p(D)\circ\partial-a_2 f_p\partial^3 .                       \tag{5}
\]
右复合 \(f_p\) 表示先乘再求导。三阶部分精确抵消。由乘积求导法则，两行的主部分别是
\[
 \begin{aligned}
   Z_p(D)&\equiv x_p(D)(f_p\partial-f_p^2)+y_p(D) f_p ,\\
   R_p(D)&\equiv x_p(D)(f_p\partial^2-f_p^2\partial)
                                  +y_p(D) f_p\partial .
 \end{aligned}                                                       \tag{6}
\]
这里等价号只忽略在 \(p\) 正则的行。因为 \(f_p\) 在无穷远正则，\(Z_p(D)\) 的增长符合 \(F\) 上限。\(R_p(D)\) 也一样，扣去的三阶行系数 \(a_2 f_p\) 是次数至多 \(\mu+3\) 的多项式。这里用到了普通行的 \(\deg a_2\le\mu+4\)，可由最大位移 \(\mu+2\) 得到。

取 \(Y=D_1\wedge\cdots\wedge D_N\in\bigwedge^N\ker\alpha_p\)，在行外积上作一次 \(R_p\) 或两次 \(Z_p\) 的替换并按下式求和
\[
 \Omega_p(Y)=
   \sum_i Y[D_i\gets R_p(D_i)]
   +2\sum_{i<j}Y[D_i\gets Z_p(D_i),D_j\gets Z_p(D_j)] .
\]
按行置换展开。由于
\[
 \Big(\sum_i f_p(z_i)\partial_i
                    +2\sum_{i<j}f_p(z_i)f_p(z_j)\Big)\Delta_N^2=0 ,
\]
所以 \(J_N(\Omega_p(Y))\) 等于把 \(Y\) 依次替入 \(-\sigma_2(D_i) f_p\partial^3\) 的电子像之和。上式由
\((f_p(z_i)-f_p(z_j))/(z_i-z_j)=-f_p(z_i)f_p(z_j)\)
直接推出。替入的三阶行在有限点全正则，因此原来的二阶有理行外积给出 \(\mathcal J\) 中的向量。

定义行泛函 \(\xi_p(D)=\operatorname{Res}_{z=p}\sigma_2(D)\)。由式 (6)，
\[
                   \iota_{\xi_p}\Omega_p(Y)=\iota_{x_p}Y .
\]
\(\alpha_p,x_p\) 独立，在普通行 \(\partial^2,\partial\) 上即可检验。因此右侧张满 \(3m-2\) 维空间 \(\ker\alpha_p\cap\ker x_p\) 的 \(N-1\) 次外幂。维数为 \(\binom{3m-2}{h-1}\)。所有其他点的替换在该处都正则，故这些下界可对 \(b\) 个点直接相加。这已证明式 (3)，没有用到下节构造。

## 4　多个简单极点同时替换

从 \(n\) 个点中任取 \(r\le h/2\) 个组成集合 \(P\)，重新编号为 \(p_1,\ldots,p_r\)。取普通行子空间
\[
 U_P=\bigcap_{p\in P}\ker\alpha_p\cap\ker x_p\cap\ker y_p ,
                  \qquad \dim U_P=3m-3r .
\]
交集的记号表示在每个点都满足三条条件。它们相互独立，因为可以先用次数至多 \(r-1\) 的 \(a_2\) 插值，再用同样次数的 \(a_1\) 插值，最后用 \(a_0\) 插值。所有行均在 \(U\) 中。由式 (6)，\(D\in U_P\) 时，\(D\circ f_p\) 对任一 \(p\in P\) 正则。更一般地，\(D\circ(\prod_{p\in P'} f_p)\) 在任意 \(P'\subseteq P\) 上也正则，由部分分式直接得到。它们在无穷远仍保持磁通上限，故仍为普通行。

先指定前 \(r\) 个带标号的电子为特殊电子，其余 \(N-r\) 个依次使用 \(U_P\) 中的普通行 \(D_{r+1},\ldots,D_N\)。定义
\[
 \begin{split}
       H_i(z)&=\prod_{j\ne i,\ j\le r}
                        \frac{(z-p_j)^2}{(p_i-p_j)^2},
   \qquad c_i(z)=\frac{H_i(z)}{z-p_i},\\
       T_i&=\partial_i+2\sum_{\nu\ne i,\ \nu\le N}f_{p_i}(z_\nu),\\
       w_{ij}&=-2\left(f_{p_i}(z_j)^2+f_{p_j}(z_i)^2
                                      -(p_i-p_j)^{-2}\right).
 \end{split}                                                         \tag{7}
\]
在指标子集 \(S\subseteq\{1,\ldots,r\}\) 上定义
\[
 \mathcal L_S=
  \sum_{\mathcal P}\prod_{\{i,j\}\in\mathcal P}w_{ij}
              \ :\!\prod_{\ell\in S\setminus V(\mathcal P)} T_\ell\!: .
                                                                         \tag{8}
\]
这里 \(\mathcal P\) 遍历 \(S\) 上的一切不交配对，含空配对，\(V(\mathcal P)\) 是配对用过的指标。冒号表示展开括号后把乘法因子全放在左边，导数只作用于最后输入。因此没有定义顺序的歧义。未出现的电子仍在式 (7) 对 \(\nu\) 的全体求和中。

在 \(S=\{1,\ldots,r\}\) 上取电子多项式
\[
 \operatorname{Alt}\left[
 \left(\prod_{i=1}^r c_i(z_i)\right)
 \left(\prod_{j=r+1}^N D_j^{(j)}\right)
                      \mathcal L_S \Delta_N^2\right].                  \tag{9}
\]
全体交替化取有符号的置换和，不除阶乘。分三步检验。

### 4.1　展开到形式外积

普通变量 \(z_j,\ j>r\) 在式 (8) 的每项中，至多对每个 \(p_i\) 取一次 \(f_{p_i}(z_j)\)。普通行先与它们的乘积复合，按本节开头的性质仍是普通行。特殊变量 \(z_i\) 只可能有零阶或一阶导数。对另一个点 \(p_j\)，若有 \(w_{ij}\)，该项已不再含 \(T_j\)。因此 \(z_i\) 在 \(p_j\) 的最高极点阶至多二，恰由 \(H_i\) 消掉。在自己的 \(p_i\) 处至多有一个简单极点，来自 \(c_i\)。无穷远最高乘子次数至多 \(2r-3\le\mu\)，所以特殊行也在 \(\widetilde U\) 中。由此式 (9) 的逐项展开是某个形式外积 \(\Omega_P\) 的 \(J_N\) 像。

### 4.2　电子像在自己的点也正则

指定 \(i\in S\)，比较式 (8) 与先作 \(T_i\)，再作 \(\mathcal L_{S\setminus\{i\}}\) 的通常算符乘积。外面的 \(\partial_j\) 打在 \(T_i\) 的乘子上会产生 \(-2 f_{p_i}(z_j)^2\)。不同 \(j\) 的混合导数全为零，因为该乘子是逐变量的和。因此逐个配对分类，得到恒等式
\[
 \mathcal L_S-\mathcal L_{S\setminus\{i\}}\circ T_i
   =-2\sum_{j\in S\setminus\{i\}}
          \left(f_{p_j}(z_i)^2-(p_i-p_j)^{-2}\right)
                         \mathcal L_{S\setminus\{i,j\}} .              \tag{10}
\]
右侧在 \(z_i=p_i\) 恒为零，其余变量可先取一般位置。左侧第二项中，
\[
 \left.T_i\Delta_N^2\right|_{z_i=p_i}=0
\]
由 \(\partial_i\log\Delta_N^2=2\sum_{\nu\ne i}(z_i-z_\nu)^{-1}\) 得到。之后的导数都不再对 \(z_i\) 微分，且之后的乘子关于 \(z_i\) 在 \(p_i\) 正则。因此 \(\mathcal L_S\Delta_N^2\) 在 \(z_i=p_i\) 取零。普通行也不对它作 \(z_i\) 微分。式 (9) 的简单极点消掉。结合第 4.1 节并用多项式恒等式，得到 \(J_N(\Omega_P)\in\mathcal J\)。

**直接复核。** 还可以在一般互异点把作用结果除以 \(\Delta_N^2\)。对 \(\log\Delta_N^2\) 的三个不同变量作混合导数为零，两个不同变量作混合导数为 \(2/(z_i-z_j)^2\)。按导数落点展开，恰好得到
\[
 \frac{\mathcal L_S\Delta_N^2}{\Delta_N^2}
 =\sum_{\mathcal P}
   \prod_{\{i,j\}\in\mathcal P}
       \left(w_{ij}+\frac{2}{(z_i-z_j)^2}\right)
   \prod_{i\in S\setminus V(\mathcal P)}
      2\sum_{\nu\ne i}\left(\frac1{z_i-z_\nu}+\frac1{z_\nu-p_i}\right).
\]
这里未配对的每个单点因子在自己的点为零。每个二点因子在任一对应点为零，因为式 (7) 中的常数项抵消另一端的取值。这是对式 (10) 的独立检查。

### 4.3　独立性

记 \(\eta_p(D)=\operatorname{Res}_{z=p}\sigma_1(D)\)。对 \(\Omega_P\) 依 \(p_1,\ldots,p_r\) 次序作外积收缩。普通行全部正则，每个特殊行只在自己的点有可能产生留数。要让每个特殊行都有一阶导数，式 (8) 中只能取空配对及所有 \(T_i\) 的微分项。相应特殊行为 \(c_i\partial\)，所取留数恰为 \(H_i(p_i)=1\)。所以
\[
 \iota_{\eta_{p_r}}\cdots\iota_{\eta_{p_1}}\Omega_P
                            =D_{r+1}\wedge\cdots\wedge D_N .           \tag{11}
\]
同样的收缩消去任一少点构造及点数相同、集合不同的构造。先以第 3 节的 \(\xi_p\) 区分双极点替换，因为本节只有零阶或一阶的特殊行。再按 \(r\) 从大到小应用式 (11)，不同 \(P\) 给独立的下界，且均独立于普通外幂。每个 \(P\) 给
\(\binom{3m-3r}{N-r}=\binom{3m-3r}{h-2r}\)
个方向。由第 2 节的单射，得到式 (2)。

最后证明式 (4)。对 \(r\le n\le h/4\)，
\[
 \frac{\binom{3m-3r}{h-2r}}{\binom{3m}h}
     =\frac{h^{\underline{2r}} (3m-h)^{\underline r}}
                 {(3m)^{\underline{3r}}}
       \ge \left(\frac{(h/2)^2\,2m}{(3m)^3}\right)^r
       =\left(\frac{h^2}{54m^2}\right)^r .
\]
加上普通空间的 \(r=0\) 项，二项式求和即得。此处的超额维数只给下界，没有将有理行中每个方向归到一个确定的普通层占据或自旋。
