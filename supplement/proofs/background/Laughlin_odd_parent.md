# 费米 Laughlin 轨道支撑空间的最小体数

2026 年 12 月 26 日　研究稿 · 未经同行评议

奇分母序列的一般证明。给出最高体数的新约束、逐角动量计数和 1/5 的显式二体与三体哈密顿量。

## 1　费米 Laughlin 态的轨道支撑空间

取球面 Laughlin 态，\(m=2r-1,\ r\ge2\)，粒子数 \(N\)，磁通 \(F=m(N-1)\)。A 为从一极开始的 \(\ell\) 个轨道 \(0,\ldots,\ell-1\)。记 \(\mathcal S_a\) 为约化密度矩阵 \(\rho_A\) 在 \(a\) 粒子扇区的像。它由所有非零 Schmidt 权重对应的 A 侧态张成。

**定义 1**　\(d_i\) 是正交归一轨道上的费米湮灭算符，\(d_I=d_{i_j}\cdots d_{i_1}\) 对 \(I=(i_1<\cdots<i_j)\)。最小体数 \(p_{\min}\) 指满足下式的最小 \(p\)

\[
H_A=\sum_{j=0}^{p}\sum_{|I|=|J|=j}h^{(j)}_{IJ}d_I^\dagger d_J\ge0,\qquad \ker H_A=\bigoplus_{a=0}^\ell\mathcal S_a . \tag{1}
\]

所有粒子数共用一套系数，允许任意轨道范围。这个问题只要求挑出正确的空间。它没有给定 Schmidt 权重，也没有要求 \(H_A\) 等于 \(-\log\rho_A\)。

> **定理 1**　若 \(2\le\ell\le N-1\)，令 \(q=1+\lfloor(\ell-1)/r\rfloor,\ \delta=\ell-1-r(q-1)\)。则

\[
p_{\min}=\begin{cases}r,&q\ge r,\\ q+\mathbf1_{\{\delta\ge q\}},&q<r.\end{cases} \tag{2}
\]

特别地，对所有 \(\ell\ge r(r-1)\)，只要 \(\ell\le N-1\) 就有

\[
\boxed{\displaystyle \nu=\frac1{2r-1}\quad\Longrightarrow\quad p_{\min}=r .} \tag{3}
\]

**定理 2**　在定理 1 的范围内，若 \(\ell\ge r(r-1)\)，在全部低体数约束之外，需要恰好 \(\ell-r(r-1)+1\) 个线性独立的 \(r\) 粒子湮灭条件。精确含义为式 (12) 中的商空间维数。每一个可取为

\[
\begin{aligned}D_K^{(r)}&=\sum_{\substack{0\le i_1<\cdots<i_r<\ell\\ \sum_\alpha i_\alpha=K}}\prod_{\alpha<\beta}(i_\beta-i_\alpha)\prod_\alpha w_{i_\alpha}\ d_{i_r}\cdots d_{i_1},\qquad w_i=\sqrt{\binom Fi},\\ B&=r(\ell-1)-\binom r2,\qquad L=\ell-r(r-1),\qquad B-2L\le K\le B-L .\end{aligned} \tag{4}
\]

\(K\) 是粒子组的轨道指标之和，相应的 \(L_z\) 为 \(rF/2-K\)。式 (4) 中的每个 \(K\) 都独立贡献一个条件。这里计数的是新湮灭条件的维数，哈密顿量的写法并不唯一。引理 4 另给出一个可覆盖更大切口的充分条件。

### 直接可用的 1/5 哈密顿量

对 \(6\le\ell\le N-1\)，定义

\[
\begin{aligned}P_{K,s}&=\sum_{\substack{0\le i<j<\ell\\ i+j=K}}(j-i)^s w_iw_j\,d_jd_i,\qquad s=1,3,\\ T_K&=\sum_{\substack{0\le i<j<k<\ell\\i+j+k=K}}(j-i)(k-i)(k-j)w_iw_jw_k\,d_kd_jd_i .\end{aligned} \tag{5}
\]

记 \(|O|^2=O^\dagger O\)。一套显式解是

\[
\boxed{\displaystyle H_A^{(5)}=\sum_{K=1}^{\ell-1}\big(|P_{K,1}|^2+|P_{K,3}|^2\big)+|P_{\ell,3}-\ell^2 P_{\ell,1}|^2+\sum_{K=\ell+6}^{2\ell}|T_K|^2 .} \tag{6}
\]

前两项选出全部二体条件。最后一项在每个列出的扇区消除一个二体条件漏掉的三粒子方向。取 \(\ell=6\) 时只有 \(K=12\)，恰好排除 \((3,4,5)\) 三个最高轨道同时占据。对 \(1/7\)，最高层是 \(2\ell+14\le K\le3\ell+2\) 的四体条件。低于最高层的条件用式 (11)、(14) 构造。

## 2　先剥离环境对计数的影响

**定义 2**　以 \(X=(x_1,\ldots,x_a)\) 表示一组粒子的坐标，\(S_a=\mathbb C[X]^{\mathfrak S_a}\) 为对称多项式环。记 \(\Delta_a=\det[x_i^{a-j}]\)，令 \(\pi_\ell\) 丢弃任何一个变量次数达到 \(\ell\) 的项。定义

\[
W_a=\pi_\ell(\Delta_a^{2r-1} S_a),\qquad u_a=\ell-1-r(a-1),\qquad W_0=\mathbb C . \tag{7}
\]

\(W_a\) 只依赖 \(\ell,r,a\)。把单项式 \(x^i\) 换成 \(|i\rangle/w_i\) 就得到正交归一轨道表示，整体常数略去。式 (7) 立即给出 \(\mathcal S_a\subseteq W_a\)。先证明关于 \(W_a\) 的结论，最后证明所述切口上两者相等。对 \(W_a\) 的代数结论适用于全部有限窗口。

**引理 1**　收缩任一粒子得到 \(d_i W_a\subseteq W_{a-1}\)。设 \(\mathcal V=\mathbb C^\ell\)。以代数对偶配对定义

\[
I_a=\{f\in\bigwedge^a\mathcal V^*: f(W_a)=0\},\qquad I_0=0 . \tag{8}
\]

则 \(I=\bigoplus I_a\) 是外代数理想。其必需的最高生成次数就是式 (1) 把 \(\mathcal S_a\) 换成 \(W_a\) 时的最小体数。

**证明**　取一个变量的系数时，余下的 \(\Delta_{a-1}^{2r-1}\) 仍是因子，且截断余下变量与取系数可交换。若 \(f\in I_a\)，则 \(f\) 在任一 \(W_{a+1}\) 的单粒子收缩上都为零，即 \(\mathcal V^*\wedge I_a\subseteq I_{a+1}\)。

令 \(f(d)=\sum_{|J|=j} f_J d_J\) 表示归一化轨道中的湮灭算符。若要使用最高 \(p\) 体条件，则取

\[
H^{[p]}=\sum_{j=1}^p\ \sum_{f\in\mathcal B_j}|f(d)|^2,\qquad \mathcal B_j\ \text{a basis of } I_j. \tag{9}
\]

对 \(a\) 粒子态 \(\psi\)，矩阵元 \(\langle0|d_T f(d)|\psi\rangle=\pm f(d_T\psi)\)。因此

\[
\psi\in\ker H^{[p]}\quad\Longleftrightarrow\quad d_T\psi\in W_j\quad\text{for every }1\le j\le\min(p,a),\ |T|=a-j. \tag{10}
\]

若 \(I\) 由不超过 \(p\) 次生成，右侧等价于 \(\psi\in W_a\)。反过来，任给式 (1) 形式的算符湮灭全部 \(W_a\)，其常数项必为零。按 \(j\) 归纳，若 \(h^{(i)}W_i=0\) 对 \(i<j\) 成立，则低体数项作用在 \(W_j\) 的收缩上均为零，高体数项在 \(j\) 粒子扇区恒为零，故 \(h^{(j)}W_j=0\)。由式 (10)，这个算符必定也湮灭 \(\ker H^{[p]}\)。因此混合不同体数的系数不能绕过所需生成次数。证毕。

为具体计算 \(I_a\)，用反序轨道实现代数对偶。令 \(Z=x_1\cdots x_a\)。记 \([Z^j]\) 为取每个变量的指数都等于 \(j\) 的系数。定义

\[
\begin{aligned}\Theta_a(P)&=\pi_\ell(\Delta_a P),\qquad P\in S_a,\\ \Theta_a(P)(\Psi)&=\frac1{a!}[Z^{\ell-1}]\,\Delta_a P\,\Psi .\end{aligned} \tag{11}
\]

若 \(\Theta_a(P)=\sum c_D\det[x_i^{D_j}]\) 且 \(D_1>\cdots>D_a\)，它对应于 \(\sum_D c_D \prod_j w_{\ell-1-D_j}\, d_{\ell-1-D_a}\cdots d_{\ell-1-D_1}\)。该配对无退化，截断不改变取到的系数。全部交替多项式都含 \(\Delta_a\)，故 \(\Theta_a\) 满射。

#### 反序下标与归一化

将第二个 Slater 行列式的指标按 \(i_1<\cdots<i_a\) 排序。两个行列式相乘时，要使每个变量的次数都是 \(\ell-1\)，只能令 \(i_j=\ell-1-D_j\)。两个行列式中取相同的排列，符号相消，共有 \(a!\) 项。故式 (11) 除以 \(a!\) 后恰读出这个构型的多项式系数。正交归一 Slater 系数比它少了 \(\prod_j w_{i_j}\) 这个因子，从归一化态读系数时需乘回来。

**定义 3**　\(a\) 体新条件空间是

\[
\mathcal P_a=I_a\big/\big(\mathcal V^*\wedge I_{a-1}\big). \tag{12}
\]

分母包含从所有更低体数条件外乘得到的关系。最大满足 \(\mathcal P_a\ne0\) 的 \(a\) 给出所求体数。

## 3　写出每个粒子数上的全部禁戒条件

定义 \(g_j\) 和完全对称多项式 \(h_j\)，负下标均取零

\[
E(t)=\prod_{i=1}^a(1-x_i t),\qquad \sum_{j\ge0}g_j(X)t^j=E(t)^{-r},\qquad \sum_{j\ge0}h_j(X)t^j=E(t)^{-1}. \tag{13}
\]

**引理 2**　令 \(u=u_a\)，则

\[
\Theta_a^{-1}(I_a)=J_a=(g_j:j>u)\subset S_a . \tag{14}
\]

若 \(u<0\)，右边含有 \(g_0=1\)。若 \(u\ge0\)，商空间的 Hilbert 级数为 \(a\times u\) 矩形的分拆生成函数。

**证明第一步。** 先证明 \(g_j\) 在 \(j>u\) 时确实给出关系。由式 (11)，只需对任意多项式 \(f\) 证明

\[
\deg_t [Z^{\ell-1}]\Big(\Delta_a^{2r} f(X)\prod_i(1-tx_i)^{-r}\Big)\le u . \tag{15}
\]

负上界表示所取系数为零。先看单个变量。设 \(p(x)=\sum_k p_kx^k\)，定义多项式 \(B(k)=\prod_{\nu=1}^{r-1}(\ell-1-k+\nu)/(r-1)!\)。用 \(\theta=x\partial_x\)，有

\[
\begin{aligned}D(p)&=[x^{\ell-1}]p(x)(1-tx)^{-r}=\sum_{k=0}^{\ell-1}B(k)p_kt^{\ell-1-k}=T(p)-R(p),\\ T(p)&=t^{\ell-1}\big(B(\theta)p\big)(1/t),\qquad R(p)=\sum_{k\ge\ell}B(k)p_k t^{\ell-1-k}.\end{aligned} \tag{16}
\]

\(B(\ell)=\cdots=B(\ell+r-2)=0\)，所以 \(R\) 的最高幂至多为 \(-r\)，而 \(T\) 的最高幂至多为 \(\ell-1\)。在每个变量上使用 \(D=T-R\)。若一项含两个 \(T\)，它先对两个变量各求至多 \(r-1\) 阶导数，再将这两个变量都置于 \(1/t\)。因 \((x_i-x_j)^{2r}\) 仍有剩余幂次，此项为零。剩余项的最高幂至多为

\[
\max\{-ra,\ \ell-1-r(a-1)\}=u . \tag{17}
\]

这证明式 (15)。将 \(g_j\) 乘上任意对称多项式时，可把乘子吸收进 \(f\)，故 \(J_a\subseteq\Theta_a^{-1}(I_a)\)。

**证明第二步。** 对 \(u\ge0\)，写 \(g_\lambda=\prod_i g_{\lambda_i}\)。长度至多 \(a\) 的各 \(g_\lambda\) 是 \(S_a\) 的一组基。事实上，取另一组 \(a\) 个变量 \(Y\)，按 \(Y\) 的单项式对称函数 \(m_\lambda\) 展开，有

\[
\prod_{i,j}(1-x_i y_j)^{-r}=\sum_{\ell(\lambda)\le a}g_\lambda(X)m_\lambda(Y)=\sum_\mu\frac{r^{\ell(\mu)}}{z_\mu}p_\mu(X)p_\mu(Y). \tag{18}
\]

这里 \(p_j=\sum_i x_i^j,\ p_\mu=\prod_i p_{\mu_i},\ z_\mu=\prod_j j^{m_j}m_j!\)，其中 \(m_j\) 是部件 \(j\) 的重数。第二个等号由指数展开得到。每个次数上右端为正权的向量外积之和，幂和乘积张成该次数，故满秩。只余 \(\lambda_1\le u\) 的基向量可能在商中非零。

另一方面，取每元次数至多 \(u\) 的任意对称多项式 \(f\)，令 \(P=Z^u\bar f(X^{-1})\)，横线仅共轭系数。式 (11) 给出

\[
[Z^{\ell-1}]\Delta_a^{2r}P f=(-1)^{r\binom a2}\int_{\mathbb T^a}|f|^2|\Delta_a|^{2r}\,d\mu . \tag{19}
\]

\(\mu\) 是单位圆乘积上的归一化均匀测度。非零 \(f\) 的右边非零，故这些 \(f\) 在式 (7) 中的像线性独立。取齐次基时，式 (19) 两侧配对的对称次数互补到 \(au\)。矩形取补给出 \(B_d(a,u)=B_{au-d}(a,u)\)，这里 \(B_d\) 表示矩形内大小为 \(d\) 的分拆数。于是上、下界逐次相等，

\[
\sum_{d\ge0}\dim(S_a/J_a)_d\,z^d=\prod_{j=1}^a\frac{1-z^{u+j}}{1-z^j},\qquad \dim W_a=\binom{a+u}{a}. \tag{20}
\]

由式 (11) 的满射性，第一步的理想包含也必为等号。\(u<0\) 时第一步已经证明 \(W_a=0\)。证毕。

## 4　用一个额外轨道生成全部高体数条件

**引理 3**　令 \(a\ge2\)，\(u=u_a\)，并写 \(X_{\hat i}=X\setminus\{x_i\}\)。将 \(a-1\) 粒子的关系 \(\Theta_{a-1}(g_k)\) 外乘一个反序指数为 \(p\) 的轨道，\(p\ge0\)。在式 (11) 的表示下，忽略共同的外乘符号，所得为 \(\Theta_a(F_{k,p})\)，其中

\[
\begin{aligned}F_{k,p}(X)&=\sum_{i=1}^a\frac{x_i^p\,g_k(X_{\hat i})}{\prod_{j\ne i}(x_i-x_j)}\\&=\sum_{d=0}^r(-1)^d\binom rd h_{p-a+1+d}(X)\,g_{k-d}(X).\end{aligned} \tag{21}
\]

当 \(k>u+r=u_{a-1}\) 时，式 (21) 的像属于 \(\mathcal V^*\wedge I_{a-1}\)。若 \(p\ge\ell\)，该像为零。

**证明**　展开外乘得到交替和，除去 \(\Delta_a\) 后，每项剩下第一行的分母。截断可以放在外乘之后，因为被删去的单变量幂次不会被其他变量降低。再由式 (13) 及部分分式分解，

\[
\begin{aligned}g_k(X_{\hat i})&=[t^k](1-x_i t)^rE(t)^{-r},\\ \sum_i\frac{1}{(1-tx_i)\prod_{j\ne i}(x_i-x_j)}&=\frac{t^{a-1}}{E(t)},\\ \sum_i\frac{x_i^n}{\prod_{j\ne i}(x_i-x_j)}&=h_{n-a+1}(X)\qquad(n\ge0).\end{aligned} \tag{22}
\]

代回得到第二行和结论。证毕。

还需说明，所有更低体数条件在 \(a\) 粒子上的后果均由式 (21) 描述。记 \(e_j\) 为基本对称多项式，设 \(B_a=\ker\Theta_a\)。有

\[
\Theta_a^{-1}(\mathcal V^*\wedge I_{a-1})=B_a+\big(F_{k,p}:k\ge0,\ k>u+r,\ p\ge0\big). \tag{23}
\]

**证明**　左侧对 \(S_a\) 的乘法封闭。把任意对称乘子写成 \(x_i\) 和 \(X_{\hat i}\) 中对称多项式的和与积，就得到其他外乘，其中 \(X_{\hat i}\) 中的乘子保留原关系。这证明右侧包含在左侧。反向用引理 2，任意低一体的关系由 \(g_k(X_{\hat i})\) 乘局部对称乘子生成。由

\[
e_j(X_{\hat i})=\sum_{d=0}^j(-x_i)^d e_{j-d}(X) \tag{24}
\]

可把局部乘子改写成全体变量的对称乘子与 \(x_i\) 的幂。代入第一行即为右侧。证毕。

**命题 1**　当 \(a\ge r+1\)，不再有新的 \(a\) 体关系。

**证明**　对任何 \(j\ge0,\ j>u_a\)，取 \(p=a-1-r,\ k=j+r\)。此时 \(p\ge0\)，且 \(k>u_{a-1}\)。式 (21) 成为

\[
F_{j+r,a-1-r}=\sum_{d=0}^r(-1)^d\binom rd h_{d-r}\,g_{j+r-d}=(-1)^r g_j . \tag{25}
\]

除最后一项外，\(h\) 的下标都为负。由式 (14)、(23)，每个生成元都来自更低体数。因此

\[
\boxed{\displaystyle I_a=\mathcal V^*\wedge I_{a-1}\quad (a\ge r+1).} \tag{26}
\]

这也适用于 \(u_a<0\)，只需取 \(j=0\)。至此已得到所有窗口的 \(r\) 体上界。证毕。

### 低体数不能再省

**命题 2**　若 \(2\le a\le r\) 且 \(u_a\ge0\)，则 \(\mathcal P_a\ne0\)。

**证明**　令 \(u=u_a\)。第一个生成元 \(g_{u+1}\) 的像非零，因为 \(\Delta_a g_{u+1}\) 每元次数至多 \(a+u\)，而 \(a+u\le\ell-1\)。用反序轨道指标的总和作分级，

\[
\begin{aligned}\deg\Theta_a(g_{u+1})&=\binom a2+u+1,\\ \min\deg(\mathcal V^*\wedge I_{a-1})&\ge\binom{a-1}{2}+u+r+1=\binom a2+u+1+(r-a+1).\end{aligned} \tag{27}
\]

零空间的最低次数约定为无穷大。第二行严格较大，故第一行不可能来自外乘。证毕。

**小窗口**　若 \(q\ge r\)，两命题已给出 \(p_{\min}=r\) 对 \(W\) 成立。若 \(q<r\)，由 \(W_{q+1}=0\) 知 \(I_{q+1}\) 是整个外幂，此后无需更高生成元。置 \(a=q+1\)，有 \(u_{a-1}=\delta\)。若 \(\delta\ge q\)，低一体外乘的最低次数至少为 \(\binom q2+\delta+1>\binom{q+1}2\)，所以 \(\Theta_{q+1}(1)\) 是新的。若 \(\delta<q\)，取 \(k=q,\ p=0\) 代入式 (21)，

\[
F_{q,0}=(-1)^q\binom rq . \tag{28}
\]

非零常数生成全部 \(I_{q+1}\)，故最小体数是 \(q\)，这里 \(\ell\ge2,\delta<q\) 保证 \(q\ge2\)。这证明了式 (2) 的全部边界。

## 5　每个连续扇区恰好一个新条件

以下取 \(a=r,\ \ell\ge r(r-1)\)。简记 \(u=u_r\ge-1,\ L=u+1,\ w=\ell-r\)。由式 (12)、(23)，最高体数的新条件空间等于

\[
\mathcal P_r\simeq J_r/\big(B_r+(F_{k,p}:k\ge L+r,\ p\ge0)\big). \tag{29}
\]

**命题 3**　\(\mathcal P_r\) 有一组齐次基

\[
[g_L],\ [g_{L+1}],\ \ldots,\ [g_{2L}] . \tag{30}
\]

**证明第一步，张成性。** 在式 (29) 中令 \(v_i=[g_{L+i}]\)，\(i\ge0\)。将 \(k=L+i+r,\ p=j-1\) 代入式 (21)，并倒转求和次序，得到

\[
\sum_{d=0}^r(-1)^d\binom rd h_{j-d}v_{i+d}=0,\qquad j\ge1. \tag{31}
\]

把 \(v_i\mapsto v_{i+1}\) 仅当作序列上的移位 \(S\)。式 (31) 表示序列 \(v=(v_i)_{i\ge0}\) 满足

\[
\left(\sum_{j\ge0}h_j t^j\right)(1-tS)^r v=v,\qquad h_jv_i=\binom{r+j-1}{j}v_{i+j}. \tag{32}
\]

第二个等式来自在序列空间中展开 \((1-tS)^{-r}\)。这里只移位序列的下标，不要求移位在商环上定义。因为 \(h_1,\ldots,h_r\) 生成 \(S_r\)，齐次 \(P\in S_r\) 满足

\[
P v_i=P(1,\ldots,1)\,v_{i+\deg P}. \tag{33}
\]

\(J_r\) 由所有 \(g_{L+i}\) 生成，故 \(v_i\) 张成。用 \(g_{L+1}v_0=g_L v_1\) 及 \(g_j(1,\ldots,1)=\binom{r^2+j-1}j\)，得

\[
\left(\binom{r^2+L}{L+1}-\binom{r^2+L-1}{L}\right)v_{L+1}=0 . \tag{34}
\]

系数严格为正。再用 \(h_1v_i=r v_{i+1}\)，得 \(v_j=0\) 对一切 \(j>L\) 成立。

**证明第二步，独立性。** 各 \(v_i\) 的次数不同，只需证明 \(0\le i\le L\) 时逐个非零。\(L=0\) 时由式 (27) 的次数比较或直接由式 (29) 看出常数没有被消去。以下令 \(L\ge1\)。

我们在每个 \(L\le n\le2L\) 上构造一个泛函 \(\Lambda_n\)，要求

\[
\Lambda_n(P g_j)=P(1,\ldots,1)\qquad (j\ge L,\ \deg P=n-j). \tag{35}
\]

这里及下文乘子均取齐次。先证明它在 \((J_r)_n\) 上定义良好。由式 (13) 求导，有

\[
\sum_{i=0}^r(-1)^i\big(k+(r-1)i\big)e_i g_{k-i}=0\qquad(k>0). \tag{36}
\]

故只需 \(g_L,\ldots,g_{L+r-1}\) 即可生成 \(J_r\)。由式 (20)，其理想的 Hilbert 级数为

\[
\operatorname{Hilb}(J_r;z)=\frac{1-\prod_{j=L}^{L+r-1}(1-z^j)}{\prod_{i=1}^r(1-z^i)}. \tag{37}
\]

分子中第一次两个不同生成次数相加是 \(2L+1\)。所以当 \(n\le2L\) 时，\(\dim(J_r)_n=\sum_{j=L}^{L+r-1}\dim(S_r)_{n-j}\)。这些生成元的乘子表示唯一，式 (35) 对该组成立。对 \(j\ge L+r\) 用式 (36) 归纳，因

\[
\sum_{i=0}^r(-1)^i\binom ri\big(k+(r-1)i\big)=0\qquad (r\ge2), \tag{38}
\]

递推前后乘子在全一处的取值之和不变，故式 (35) 对全部 \(j\ge L\) 成立。

接下来必须检查式 (29) 分母的两部分。对任意齐次乘子 \(P\)，若 \(P F_{k,p}\) 的次数是 \(n\)，用式 (31) 的下标替换得

\[
\Lambda_n(P F_{k,p})=(-1)^r P(1,\ldots,1)[t^{p+1}](1-t)^r(1-t)^{-r}=0 . \tag{39}
\]

最后处理轨道截断核 \(B_r\)。Schur 多项式 \(s_\lambda\) 乘 \(\Delta_r\) 后是指标为 \(\lambda_i+r-i\) 的交替行列式，故 \(B_r\) 由 \(\lambda_1>w\) 的 Schur 张成。由 Jacobi–Trudi 行列式沿第一行展开，以及 \(\Theta_r(h_j)=0\) 对 \(j>w\) 成立，得到

\[
B_r=(h_j:j\ge w+1),\qquad w+1=L+(r-1)^2 . \tag{40}
\]

设 \(w+1\le d\le n\le2L\)。这强制 \(L\ge(r-1)^2\)，从而 \(d-r(r-1)\ge0\)。用 \(E^{r-1}E^{-r}=E^{-1}\) 写成

\[
h_d=\sum_{j=d-r(r-1)}^d A_j g_j,\qquad A_j=[t^{d-j}]E(t)^{r-1}. \tag{41}
\]

若 \(j<L\)，则 \(A_j\) 含有因子 \(e_r^{L-j}\)。因为 \(r-1\) 个因子若都取至多 \(r-1\) 次，总次数至多 \((r-1)^2\)，而 \(d-j\ge(r-1)^2+L-j\)。每多一次就至少多选一个最高次项。

对这些小下标，利用式 (36) 的 \(k=j+r\) 形式

\[
(-1)^r(j+r^2)e_r g_j=-\sum_{i=0}^{r-1}(-1)^i\big(j+r+(r-1)i\big)e_i g_{j+r-i}. \tag{42}
\]

每次只消耗一个 \(e_r\)，下标至少升一，故可一直消去到全部下标都不小于 \(L\)。式 (38) 保证每次替换都保持乘子在全一处的取值之和。原先这个和为 \(\sum_j A_j(1,\ldots,1)=(1-1)^{r(r-1)}=0\)。故 \(\Lambda_n(P h_d)=0\) 对任意相应次数的乘子成立。式 (39)、(40) 的两类关系均被消掉，而 \(\Lambda_n(g_n)=1\)。这证明了式 (30)。证毕。

## 6　最高层条件的显式系数

**定理 2 的证明。** 取 \(D_1>\cdots>D_r\ge0\) 且 \(\sum_i D_i=\binom r2+n\)。由式 (13) 在行列式每行展开，

\[
\begin{aligned}[x_1^{D_1}\cdots x_r^{D_r}]\Delta_r g_n&=\det_{i,j}\binom{D_i+j-1}{r-1}\\&=\frac{\prod_{i<j}(D_i-D_j)}{\prod_{j=1}^{r-1}j!}.\end{aligned} \tag{43}
\]

第一行的每列是 \(D_i\) 的至多 \(r-1\) 次多项式。行列式交替，故与 Vandermonde 成比例。取 \(D_i=r-i\) 时矩阵为上三角，主对角元全为一，得到比例常数。改用 \(D_\alpha=\ell-1-i_\alpha\)，则

\[
\sum_\alpha i_\alpha=B-n,\qquad D_\alpha-D_\beta=i_\beta-i_\alpha . \tag{44}
\]

式 (30) 给出 \(L\le n\le2L\)。由式 (11) 恢复球面单粒子归一化后，正好得到式 (4)。这些算符在模掉全部低体数后逐一独立且张满，故均不可省。证毕。

### 1/5 的二体部分

令 \(m=5\)。\((y-x)^5\) 使得对 \(y\partial_y-x\partial_x\) 取一次或三次后再令 \(y=x\)，结果均为零。它们给出的两个权函数是 \(j-i\) 和 \((j-i)^3\)。当 \(K\le\ell-1\) 时没有越界对。\(K=\ell\) 时唯一越界对 \((0,\ell)\) 可以通过权函数 \((j-i)((j-i)^2-\ell^2)\) 消去。这证明式 (6) 中的二体条件全部有效。

在 \(K=1,2\) 每个和只有一对轨道。\(3\le K\le\ell-1\) 时至少有两个不同的正差，两个权函数独立。\(K=\ell\) 的组合也非零。故二体条件的独立数为

\[
2+2(\ell-3)+1=2\ell-3=\binom\ell2-\binom{\ell-2}2=\dim I_2 . \tag{45}
\]

结合定理 2 与式 (26)，即得式 (6)。对 \(1/3\) 只用式 (4)，便回到 \(1\le K\le\ell-1\) 的二体条件。对更高分母，式 (14) 给出各低层生成元，取其对称多项式倍数再用式 (11) 读系数，线性去重即可。只需保留 \(a\) 变量对称总次数不超过 \(a(\ell-a)\) 的项，因为再高都被截断。

## 7　从截断空间得到真正的 Schmidt 支撑

**引理 4**　若 \(2\le\ell\le N-1\)，则 \(\mathcal S_a=W_a\) 对全部 \(a\) 成立。若 \(r\ge3\)，另一个足够的范围是 \(\ell\ge2,\ N\ge2+\lfloor(\ell-2)/r\rfloor+\lceil\ell/(r-1)\rceil\)。后者同样适用于定理 1、2。

**证明**　先取 \(r\ge3\)。令 \(b=N-a\)，B 侧的轨道指标反转为 \(F-i\)。分去同组 Vandermonde 后的跨组核和两侧上限为

\[
K(X,Y)=\prod_{i=1}^a\prod_{j=1}^b(1-x_i y_j)^m,\qquad u_a=\ell-1-r(a-1),\quad v_a=F-\ell-r(b-1). \tag{46}
\]

\(a>q\) 时 \(W_a=0\)。若 \(a=0\)，则 \(v_0=(r-1)(N-1)-\ell\ge0\)，由式 (19) 取 \(f=1\) 知 B 侧截断后不为零，故真空在支撑内。若 \(1\le a\le q\)，因为 \(q=\lceil\ell/r\rceil\le\ell/2\)，有

\[
b\ge\ell+1-q>a,\qquad v_a=ma+(r-1)(b-1)-\ell\ge ma,\qquad mb\ge u_a . \tag{47}
\]

这里每个 \(y_j\) 在 \(K\) 中的次数至多 \(ma\)。由式 (19) 的正定性，乘上 \(\Delta_b^m\) 再截断 B 侧，对这整个系数空间是单射。因而这一侧的删行列不会减少秩。

还需验证跨组核在 X 侧能提供所有所需的对称多项式。写

\[
G(t)=\prod_{j=1}^b(1-y_jt),\qquad G(t)^m=\sum_{j=0}^{mb}A_jt^j,\qquad K(X,Y)=\sum_{\lambda\subseteq (mb)^a}m_\lambda(X)\prod_{i=1}^a A_{\lambda_i}. \tag{48}
\]

分拆用零补至 \(a\) 个部件。由 [Raicu、Sam、Weyman 与 Yang 定理 1.4](https://arxiv.org/pdf/2602.15175#page=2)，对 \(b\) 次二元型 \(G\)，其 \(m\) 次幂的系数之间不存在次数至多 \(b\) 的非零齐次多项式关系。这里每个乘积均为 \(a\) 次，且 \(a\le b\)。先将 \(G\) 齐次化，若在常数项为一的图上有线性关系，由齐次性缩放到所有常数项非零的 \(G\)，就得到定理禁止的关系。因此式 (48) 的各个 Y 侧系数线性独立。

所以 A 侧可取得每元次数至多 \(mb\) 的全部对称多项式。因 \(mb\ge u_a\)，由式 (19)、(20) 已足以张满 \(W_a\)。特别地，这一论证分别处理了跨组核和轨道截断。可与 [Gangl 等的粒子切割推论 5.1](https://arxiv.org/pdf/2507.06220v3#page=14) 对照。

对引理所列的第二个范围，令 \(a_+=1+\lfloor(\ell-2)/r\rfloor\)。若 \(u_a>0\)，则 \(a\le a_+\)，此时 \(b\ge1+\lceil\ell/(r-1)\rceil>a\)，仍有 \(v_a\ge ma,\ mb\ge u_a\)。若 \(u_a=0\)，只需保留双次数为零的常数项，因 \(u_a+v_a=(r-1)N\)，两侧作用后均非零。真空扇区仍有 \(v_0\ge0\)。这就覆盖了第二个范围。

最后取 \(r=2\)。这时式 (47) 的 \(v_a\ge ma\) 不总成立。使用随包前稿 Laughlin_OES_full.html 的第 58 式。此处 \(u_a\le b,\ v_a\ge a\)，较小矩形的每个分拆转置后都能放入另一侧，故前稿给出的每块秩恰为式 (20) 的系数，得到 \(\mathcal S_a=W_a\)。这一步只用于 \(1/3\)，更高奇分母的证明没有调用前稿的 \(1/3\) 结论。证毕。

综合引理 1、命题 1、命题 2、小窗口讨论和引理 4，得到定理 1。作为推论，对这里的窗口和所有奇数 \(m\ge3\)，在 \(1\le a\le q\) 时

\[
\operatorname{rank}\rho_{A,a,d}=[z^d]\prod_{j=1}^a\frac{1-z^{u_a+j}}{1-z^j},\qquad d=\sum_{\alpha=1}^a i_\alpha-m\binom a2 . \tag{49}
\]

**边界**　这给出 [Hermanns 等的有限尺寸计数问题](https://arxiv.org/pdf/1009.4199#page=2) 中的一段明确范围。超出引理 4 的范围后，本文对 \(W_a\) 的代数计算仍然成立，但需要重查 \(\mathcal S_a=W_a\)。本文没有给出所有大窗口的 \(1/5\) 或更高奇分母 OES 公式，也没有证明固定实空间作用半径或谱隙。

## 8　独立构造轨道矩阵

压缩包内的 fermion_verify.py 采用有理线性代数。球面权重是可逆的单粒子对角缩放，脚本使用未归一化单项式坐标。先用 orbital_check.py 直接展开 Vandermonde 幂，由 edge_ideal.py 生成低一体的全部关系。对 \(1/5\)，另外直接使用式 (6) 的二体算符。再检验式 (4) 的每一行确为关系，计算加入前后各个角动量块的秩差，并核对到首个必须整体消失的粒子数。

|填充|窗口范围|核对分块数|最高层新条件数|
|---|---|---|---|
|\(1/3\)|\(2\) 至 \(12\)|736|\(\ell-1\)|
|\(1/5\)|\(4\) 至 \(15\)|1077|\(\max(0,\ell-5)\)|
|\(1/7\)|\(9\) 至 \(18\)|851|\(\max(0,\ell-11)\)|

共 2,664 个分块。检查对象是单侧截断空间 \(W_a\) 的算符条件。式 (47)、(48) 关于整个环境的结论来自解析证明。解压后用 Python 与 SymPy 执行 python -B fermion_verify.py，逐窗口输出见 fermion_verify.log。研究稿未经独立同行复核，未对优先权作判断。
