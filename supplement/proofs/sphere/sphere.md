# 有限球面上排除不同体数的相消

这里给出 minimum.md 第 2 节第三条的一个独立证明，并给出显式充分界。只从既有三层代数笔记取切片定理 B。以下幂次界都为方便证明而选取，没有优化。

## 1　假设和充分界

设 \(k\ge2\) 是当前最高体数，其相对角动量上限为 \(T_k\)，磁通 \(F=7n-5\)。记
\[
 \begin{aligned}
 D_k&=\bigoplus_t D_{k,t},\qquad
 W_{k,m}=D_{k,m}\cap\ker\sum_i\partial_i,\\
 s_l&=l(l-1)-1+\sum_{i=0}^{l-1}(\lfloor i/3\rfloor-1),\\
 b&=12k,\qquad R=kb=12k^2,\qquad L_m=(k-2)(m+R),\\
 A_k&=33k^2-15k+T_k+L_{T_k},\\
 n_k&=\max\left\{\left\lceil\frac{A_k+5}7\right\rceil,\
             7(4k+A_k-s_{4k})+38\right\}.
 \end{aligned}\tag{B1}
\]
\(s_l\) 来自式 (2) 中最小的 \(l\) 个行位移。\(A_k\) 是下面检验用的 \(4k\) 人多项式总次数上界。\(n\ge n_k\) 同时保证 \(F\ge A_k\) 及切片定理 B 对 \(4k\) 人、所有 \(t\le A_k\) 成立。

**命题**　若 \(n\ge n_k\) 且 \(H\Psi_n=0\)，则每个 \(k\) 体项都单独消灭 \(\Psi_n\)。更强地，\(h_k\) 在 \(D_k\) 与物理磁通截断的交上恒为零。

**证明的目标**　球面旋转由总导数、总次数及
\[
 \mathcal U=\sum_{i=1}^k(Fz_i-z_i^2\partial_i)
\]
生成。\(D_k\) 对这些算符封闭，见 descent.md 以及三层代数笔记引理 1。和磁通截断取交后仍封闭。记 \(h_{k,m}\) 为 \(h_k\) 在最低总次数 \(m\) 的最高权向量上的作用。只需按 \(m=T_k,T_k-1,\ldots,0\) 证明
\[
 h_{k,m} W_{k,m}=0.\tag{B2}
\]
由旋转不变性，同一结论自动传给各自的角动量后代。

## 2　从 \(4k\) 个电子中单独取出最高体数

取互不相交的 \(k\) 个四人组，组 \(i\) 的坐标按 \(z_i,u_i,v_i,l_i\) 排列。取互异的非零复数 \(w_1,\ldots,w_k\)。定义
\[
 \begin{aligned}
 d^j_{w,x}&=\left.\frac1{j!}\partial_x^j\right|_{x=w},\\
 \mathcal C_i&=\sum_{\pi\in S_{\{0,1,2,3\}}}\operatorname{sgn}(\pi)
 d^{\pi(0)}_{w_i,z_i}d^{\pi(1)}_{w_i,u_i}
 d^{\pi(2)}_{w_i,v_i}d^{\pi(3)}_{w_i,l_i},
 \qquad \mathcal C=\prod_i\mathcal C_i .
 \end{aligned}
\]
目标的四人阶至少 8，而 \(\mathcal C_i\) 只取总次数 6。对 \(H\Psi_n=0\) 施加 \(\mathcal C\)，凡是漏掉一整个四人组的项都为零。剩下的项只能是每组各取一人的 \(k\) 体项。交换组内人选，输入波函数和检测各给一次负号，故全部 \(4^k\) 项相同。于是 \(\mathcal C h_k^{(z)}\Psi_n=0\)。

\(h_k^{(z)}\) 只作用于 \(z_1,\ldots,z_k\)，且保持其总次数。将所有 \(w_i\) 同比缩放，\(4k\) 人总次数 \(t\) 的贡献为缩放次数 \(t-6k\)，所以各 \(t\) 分别等于零。再取所有外部系数，切片定理 B 给出
\[
 \mathcal C h_k^{(z)} P=0,\qquad
 P\in\bigoplus_{t\le A_k}D_{4k,t} .\tag{B3}
\]
先得到这一空间上的恒等式，之后可对每组固定的 \(w\) 选择依赖 \(w\) 的输入。

**引理 1**　给定 \(p\in W_{k,m}\)，设
\[
 B(x)=\prod_{a=1}^k(x-w_a),\qquad Z=k^{-1}\sum_i z_i .
\]
则
\[
 \left[h_k^{(z)}\left(p(z)Z^t\prod_i B(z_i)^{12}\right)\right]_{z=w}
 =0,\qquad 0\le t\le L_m .\tag{B4}
\]

**证明**　对 \(p\) 的任一微分行列式表示，记其行为 \(A_i=x^{d_i+r_i}\partial_x^{r_i}\)。把 \(Z^t\) 展成各单项式并用线性组合处理。对 \(t_1+\cdots+t_k=t\)，取以下 \(4k\) 行作用于 \(\Delta_{4k}^2\)，其中 \(M_f\) 表示乘以 \(f\)。
\[
 \begin{aligned}
 \widetilde A_i&=M_{x^{t_i}B^{12}}\circ A_i\circ M_{B^{-6}},
       &&1\le i\le k,\\
 S_{a,r}&=(x-w_a)\prod_{c\ne a}(x-w_c)^4\partial_x^r,
       &&1\le a\le k,\quad r=0,1,2 .
 \end{aligned}\tag{B5}
\]
\(\widetilde A_i\) 的每个微分系数在 \(w_a\) 处至少有 \(12-6-2=4\) 个零点，没有极点，因而是多项式。其最大行位移为至多 \(d_i+t_i+6k\)，而 \(S_{a,r}\) 的为 \(4k-3-r\)。所得多项式的总次数至多
\[
 4k(4k-1)+m-k(k-1)+t+6k^2+12k(k-1)
 =33k^2-15k+m+t\le A_k .
\]
因此可以代入式 (B3)。

先看组内三个旁观变量，它们的单变量检测次数都至多为 3。式 (B5) 中只有该组的三行 \(S_{a,r}\) 能分给这三个变量。令 \(a',b',c'\) 是它们相对 \(w_a\) 的偏移。内部 \(\Delta_3^2\) 给 6 次，三行多项式各给 1 次，三行至多降低 \(0+1+2\) 次。要通过检测，三个导数必须全打在内部平方差上。去掉非零常数后恰为
\[
 a'b'c'\det[\partial_j^r]_{r=0,1,2}\Delta_3^2
 =132\,a'b'c'\Delta_3 .
\]
因此只能取三个旁观变量次数 \(1,2,3\) 的排列，交替求和非零，活跃变量只能取零次。不同旁观组间给出非零常数。活跃变量交叉差给每列 \(B(z_i)^6\)，恰被右复合的 \(M_{B^{-6}}\) 消去。最后对 \(t_i\) 作多项式展开中的带权求和，因各列分配的权重对称，得到 \(Z^t\)。所得等式是非零常数乘式 (B4)，引理得证。

## 3　按相对角动量递降

现假设所有 \(m'>m\) 已满足式 (B2)，取 \(p\in W_{k,m}\)。记
\[
 q=h_{k,m}p,\qquad D=kF-2m,\qquad
 p_j=\frac{\mathcal U^j p}{D^{\underline j}},\quad
 q_j=\frac{\mathcal U^j q}{D^{\underline j}}\quad(0\le j\le D).
\]
\(D^{\underline j}=D(D-1)\cdots(D-j+1)\)。在 \(z_i=u+\xi_i,\ \sum_i\xi_i=0\) 下，
\[
 p_j(z)=u^j p(\xi)+\text{相对总次数大于 }m\text{ 的项} .\tag{B6}
\]
确实，令 \(\overline{\xi^2}=k^{-1}\sum_i\xi_i^2\)，有
\[
 \mathcal U=kFu-(u^2+\overline{\xi^2})\partial_u
 -\sum_i(2u\xi_i+\xi_i^2-\overline{\xi^2})\partial_{\xi_i}.
\]
最后的向量场与 \(\sum_i\xi_i=0\) 相切。在 \(u^j p(\xi)\) 上保持相对次数 \(m\) 的部分为 \((D-j)u^{j+1}p(\xi)\)。其余部分只会提高相对次数，归纳即得式 (B6)。

任一角动量分解中，最小的相对次数可直接由式 (B6) 读出。不同 \(j\) 有不同的 \(u\) 幂，同一 \(j\) 取最高权空间的基，故最低部分不能相互抵消。式 (B4) 中的输入属于 \(D_k\)，相对次数至少为 \(m\)。在恰好 \(m\) 次上其系数为
\[
 p(\xi)u^t B(u)^{12k},\qquad B(u)^b=\sum_{a=0}^R c_a u^a.
\]
故输入在相对角动量 \(m\) 的分量恰为 \(\sum_{a=0}^R c_a p_{a+t}\)。所有更高分量由归纳假设或截断消灭。由式 (B4) 得到
\[
 \sum_{a=0}^R c_a q_{a+t}(w)=0,\qquad 0\le t\le L_m .\tag{B7}
\]

## 4　二元齐次多项式给出的矛盾

反设 \(q\ne0\)。取互异非零的 \(w_i\) 使 \(q(w)\ne0\)。令 \(\ell_i=X+w_iY\)。将所有后代的取值放入一个二元齐次多项式
\[
 G(X,Y)=\sum_{j=0}^D\binom Dj q_j(w)X^{D-j}Y^j
 =X^{-m}\prod_i\ell_i^F\,q(w_1/\ell_1,\ldots,w_k/\ell_k).\tag{B8}
\]
令 \(X=1\)，右侧是 \(\exp(Y\mathcal U)q\) 在 \(w\) 的值。对单变量单项式 \(z^a\)，该指数算符给 \(z^a(1+Yz)^{F-a}\)，逐项相乘即得。再以次数 \(D\) 齐次化给出式 (B8)。因为 \(w_i\ne0\)，各 \(\ell_i\) 与 \(X\) 互素，且 \(\deg_i q\le m\)，故
\[
 G(1,0)\ne0,\qquad \prod_i\ell_i^{F-m}\mid G .
\]
取常系数微分算符
\[
 \mathcal L=\prod_{i=1}^k(\partial_Y-w_i\partial_X)^b
 =\sum_{a=0}^R c_a\,\partial_Y^a\partial_X^{R-a}.
\]
逐项求导，用式 (B7)，有
\[
 [X^{D-R-t}Y^t]\,\mathcal L G
 =D^{\underline R}\binom{D-R}t\sum_{a=0}^R c_a q_{a+t}(w)
 =0\quad(0\le t\le L_m).\tag{B9}
\]
另一方面，第 \(i\) 种导数消灭 \(\ell_i\)，其他每次求导最多使该因子的重数下降一。于是
\[
 \mathcal L G=\prod_i\ell_i^{F-m-(k-1)b}\,Q(X,Y),\qquad
 \deg Q\le D-R-k(F-m-(k-1)b)=L_m .
\]
在 \(X=1,Y=0\) 处前面的乘积为 1。式 (B9) 迫使 \(Q(1,Y)\) 在 \(Y=0\) 至少消失 \(L_m+1\) 阶，故 \(Q=0\)。

这又不可能。依次做这 \(R\) 次求导，因 \(F-m>R\)，每个非零中间结果都仍被所有 \(\ell_i\) 整除。若下一次 \(\partial_Y-w_i\partial_X\) 把它送到零，换成坐标 \((\ell_i,Y)\) 可知它只是 \(\ell_i\) 的多项式，不能再被任何 \(\ell_j\ (j\ne i)\) 整除。这里用到 \(k\ge2\)。从 \(G\ne0\) 出发得到 \(\mathcal L G\ne0\)，矛盾。

故 \(q=0\)。这就完成式 (B2) 的递降证明。删去已单独消灭目标的最高体数，再逐级降至二体，最后常数项也为零。命题得证。

## 5　可取的尺寸界

把每种体数的 \(n_k\) 取最大值，再与图态构造的下界取最大值，即可用于 minimum.md 的定理 2 和 3。将式 (B1) 在 \(T_k=0\) 处代入，第二个数较大。随 \(T_k\) 每增加 1，第二个数增加 \(7(k-1)\)，第一个数至多增加 \(\lceil(k-1)/7\rceil\)。于是对全部非负整数截断都有
\[
 \begin{array}{c|rrrrrrrrr}
 k&2&3&4&5&6&7&8&9&10\\\hline
 n_k(0)&430&1683&4308&8816&15711&25490&38664&55737&77206
 \end{array}
 \qquad n_k(T_k)=n_k(0)+7(k-1)T_k .
\]
令 \(T\) 是九体及以下的统一上限，便可取
\[
 \begin{aligned}
 n_0^{(9)}(T)&=\max\bigl(\{37\}\cup\{n_k(T):2\le k\le9\}\bigr)=55737+56T,\\
 n_0^{(10)}(T)&=\max\{461,n_0^{(9)}(T),n_{10}(94)\}
 =\max\{55737+56T,83128\}.
 \end{aligned}\tag{B10}
\]
尤其，若最高体数至多为九，要求在每个充分大闭壳上唯一，则必须满足
\[
 T(n)>\frac{n-55737}{56},\qquad
 \liminf_{n\to\infty}\frac{T(n)}{n}\ge\frac1{56}.
\]
因此连随尺寸次线性增加的截断也不够。式 (B10) 只给证明保证成立的充分界，实际最早出现竞争态的尺寸仍未知。十体上界及给定磁通的唯一性证明均不使用这些大数。
