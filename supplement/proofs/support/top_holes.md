# 最高已占 \(\Lambda\) 层空穴与低体正项留下的额外分支

球面正向三层 Jain \(3/7\)，乘 Jastrow 平方后完全投影到电子最低朗道能级。本文先处理**最低 CF 能量的一整支单孔**，再处理任意 \(h\) 个洞全在最高已占层。所有体数界都允许相互作用依赖尺寸，也允许破坏旋转对称性。所说低体正项是对**局部电子矩阵**的正半定要求。

## 1　单空穴答案

本篇给出沿投影前空穴对偶和颜色消元的证明。[第二十三篇定理 53](mixed_cut.md)另用外侧电子直接读数，将式 (1) 的尺寸降到 \(m\ge2k+5\)，式 (2) 的下界加强为 \(1+\lfloor(N-14)/6\rfloor\)。两条证明对内侧都只要求取像。

取
\[
       N=3m-1,\qquad F=N_\phi=7m-7,\qquad N_\phi^*=m-3.
\]
三个 \(\Lambda\) 层的容量为 \(m-2,m,m+2\)，相应自旋为 \((m-3)/2,(m-1)/2,(m+1)/2\)。用 \(C_{\rm top}\) 表示占据数为 \((m-2,m,m+1)\) 的所有 Slater 态在乘积及投影后的张成。用 \(C\) 表示三个层任一处单洞的普通空间，\(Z=\ker B_{10,95}\)。在电子球面内积下定义
\[
 \rho_s(X)=\operatorname{Tr}_{N-s}(P_X/\dim X),
                 \qquad R_s(X)=\operatorname{im}\rho_s(X).
\]
这里 \(P_X\) 是正交投影，\(R_s(X)\) 等于全部 \(\Psi\in X\) 的所有 \(s\) 人切片的张成。

**定理 22。** 对任意整数 \(k\ge1\)，只要 \(m\ge12k+8\)，则同时对所有 \(1\le s\le k\) 有
\[
 \boxed{\quad R_s(C_{\rm top})=R_s(C)=R_s(Z)=C_s(F)=W_s(F).\quad}      \tag{1}
\]
这里 \(C_s(F)\) 是同一电子磁通下，按 \(s\) 人重新确定有效磁通、用前三层全部 Slater 态得到的投影像。\(W_s(F)\) 为二阶以内的平面微分行像与球面电子空间的交，见第 2 节。在式 (1) 的范围内，三个全局空间的维数及总角动量为

| 空间或商空间 | 自旋 \(L\) | 新增维数 |
|---|---:|---:|
| \(C_{\rm top}\) | \((m+1)/2\) | \(m+2\) |
| \(C/C_{\rm top}\) | \((m-1)/2,(m-3)/2\) 各一份 | \(2m-2\) |
| \(Z/C\) | \((m-3)/2\) 另一份 | \(m-2\) |

所以，最高 \(k\) 体的局部正项之和若以 \(C_{\rm top}\) 为零能，必保留整个 \(4m-2\) 维的 \(Z\)。其中至少 \(3m-4\) 个方向在所要保留的多重态之外。对 \(m\ge20\)，在固定 \(N,F\) 扇区精确选出这一支所需的最小最高体数满足
\[
 \boxed{\quad
 1+\left\lfloor\frac{m-8}{12}\right\rfloor
  =1+\left\lfloor\frac{N-23}{36}\right\rfloor
    \ \le\ p_{\rm ff}(C_{\rm top})\ \le\ N .
 \quad}                                                               \tag{2}
\]
因而 \(p_{\rm ff}(C_{\rm top})=\Theta(N)\)。单为证明这个体数结论，强制保留 \(C/C_{\rm top}\) 已经足够。即使不使用十体模型的全核上界，也能证明式 (2)。

## 2　将问题留在投影前的两组空间

下文的论证对多个空穴同时成立。取
\[
 N=3m-h,\quad F=7m-2h-5,\quad h\ge1,\quad m\ge12k+2h+6 .                 \tag{3}
\]
定义 \(C_{{\rm top},m,h}\) 为占据 \((m-2,m,m+2-h)\) 的普通投影像。所有层内轨道选择都保留。\(C_{m,h}\) 允许任意分配 \(h\) 个洞。单人空间 \(V_F=\mathbb C[z]_{\le F}\)，\(z=v/u\)。令
\[
 \begin{split}
 \Delta_s&=\prod_{i<j}(z_j-z_i),\\
 D_s&=\operatorname{span}\{\det[z_j^{d_i+r_i}\partial_j^{r_i}]\Delta_s^2:
                  0\le r_i\le2,\ d_i+r_i\ge0\},\\
 W_s(F)&=D_s\cap\bigwedge^s V_F,\qquad
                  \mathcal J_{m,h}=W_N(F).
 \end{split}
\]
行参数均为整数。已知 \(C_{{\rm top},m,h}\subseteq C_{m,h}\subseteq\mathcal J_{m,h}\subseteq Z_{m,h}\)。[带电支撑定理的证明](charged_locality.md)给出三个具体引理。

1. 任意 \(s\) 人切片把 \(\mathcal J_{m,h}\) 送进 \(W_s(F)\)。沿旁观列展开微分行列式、对跨组因子用乘积法则即可。
2. 令 \(j=N-k\)。投影前把保留的 \(k\) 人称为内侧，其余 \(j\) 人为外侧。把各自的 \(\Delta^2\) 提出后，两侧的单粒子双次数分别为 \((m+2j-1,2)\) 和 \((m+2k-1,2)\)。记乘回各自平方后的整个反对称试探空间为 \(\mathcal T_{\rm in},\mathcal T_{\rm out}\)。原 \(N\) 人试探态在 \(\mathcal T_{\rm in}\otimes\mathcal T_{\rm out}\) 内。外侧参数 \(b=m+2k,\ H=3b-j=7k+h\)。式 (3) 保证 \(b\ge2H+6\)，故外侧电子投影在 \(\mathcal T_{\rm out}\) 单射。见[同稿第 5 节](charged_locality.md)的分组证明。
3. [线性磁通引理](linear_cap.md)给 \(F\ge6(k-1)\) 时 \(C_k(F)=W_k(F)\)。式 (3) 远强于这个条件。

所以我们只需证明由**限定洞所在层**的输入、对外侧取任意线性泛函，投影前已能张满 \(\mathcal T_{\rm in}\)。这个命题并不从全部三层洞的支撑等式自动得到。

## 3　物理单洞到一个颜色的投影

单粒子空间
\[
 E=\operatorname{Sym}^{m-1}U\otimes\operatorname{Sym}^2\bar U
   =E_0\oplus E_1\oplus E_2=\Lambda_0\oplus\Lambda_1\oplus\Lambda_2 ,
\]
其中 \(U\) 是由 \(u,v\) 张成的旋量表示。第一种分解按反全纯单项式，第二种按物理总自旋。取
\[
 e_{r,i}=u^{m-1-i}v^i\bar u^{\,2-r}\bar v^r,\qquad
 E_r=\operatorname{span}_{0\le i<m}e_{r,i}.
\]
第一种分解各有 \(m\) 维，不是物理能级分解。颜色坐标泛函一律取代数对偶，毋须这些坐标在物理内积中正交。

**最高自旋商。** 用旋量的不变交替张量作等变识别 \(\bar u\mapsto v,\ \bar v\mapsto-u\)。两份全纯二元式相乘得到等变满射
\[
 M:E\longrightarrow\operatorname{Sym}^{m+1}U,\qquad
               M(e_{r,i})=(-1)^r u^{m-1-i+r}v^{i+2-r}.                \tag{4}
\]
确实 \(i+2-r\) 取遍 \(0,\ldots,m+1\)。它在低两层为零，并在最高自旋的 \(\Lambda_2\) 上为同构。也可直接看到补齐低两层所乘的 \(u\bar u+v\bar v\) 在代换下为零，且核维数 \(2m-2\) 刚好等于两层维数之和。

**洞要取对偶。** 固定满壳体积向量 \(\Omega\in\bigwedge^{3m}E\)。用收缩给出
\[
                 \bigwedge^h E^*\longrightarrow\bigwedge^{3m-h} E,
                      \qquad \eta\longmapsto\iota_\eta\Omega .         \tag{5}
\]
这是等变同构，因为满壳的行列式表示平凡。单洞“仅在最高层”的协向量空间是消去 \(\Lambda_0\oplus\Lambda_1\) 的
\[
                L=\operatorname{im}M^*\ \subset E^* .
\]
对 \(h\) 个洞，相应空间是 \(\bigwedge^h L\)。这是从满壳中收缩掉 \(h\) 条最高层轨道，不要求能对每个外侧配置单独指定一支物理颜色。

设 \(t_s\) 为提取次数 \(m+1\) 的二元式中 \(u^{m+1-s}v^s\) 系数的泛函。令越界的 \(e_{r,i}^*\) 为零。由式 (4) 有
\[
             M^*t_s=e_{0,s-2}^*-e_{1,s-1}^*+e_{2,s}^*,
                           \qquad 0\le s\le m+1 .                     \tag{6}
\]
特别地，限制映射 \(p_0:L\to E_0^*\) 是满射，其 \(m\) 个主元为 \(s=2,\ldots,m+1\)。等价地，\(M|_{E_0}\) 是乘 \(v^2\) 的单射。基的归一化可改变式 (6) 的非零系数，不改变主元。于是
\[
                \bigwedge^h p_0:\bigwedge^h L\longrightarrow
                                      \bigwedge^h E_0^*
                 \quad\text{为满射}.                                  \tag{7}
\]
逐个楔乘 \(M^*t_{i+2}\) 即为显式右逆。式 (6) 中另外两项都真实存在，必须控制它们的贡献。

## 4　带颜色的内侧块及三角消元

记 \(q=m+2j-1\)。内侧按颜色人数 \(\mathbf a=(a_0,a_1,a_2),\ \sum a_r=k\) 作直和
\[
        \mathcal T_{\rm in}=\bigoplus_{\mathbf a}\mathcal T_{\mathbf a},
 \qquad
 \mathcal T_{\mathbf a}
    =\Delta_k^2\bigotimes_{r=0}^2 \bigwedge^{a_r}
        \big(\operatorname{Sym}^{q}U\,\bar u^{\,2-r}\bar v^r\big),       \tag{8}
\]
右侧按自然的外积嵌入交替化。令 \(\mathcal R\) 为仅从 \(\bigwedge^h L\) 的输入出发，乘全体 \(\Delta_N^2\) 后取外侧全部泛函的内侧张成。暂时两侧都不作电子投影。

### 4.1　漏入项的确切方向

要取块 \(\mathbf a\)，指定外侧颜色人数
\[
                    \mathbf d=(m-h-a_0,m-a_1,m-a_2).                 \tag{9}
\]
由式 (3) 各项非负。在颜色洞人数为 \(\boldsymbol\beta=(\beta_0,\beta_1,\beta_2)\) 的输入分量上，外侧取式 (9) 后内侧人数只能是
\[
       \mathbf a'=\mathbf a+(h,0,0)-\boldsymbol\beta
                  =(a_0+\beta_1+\beta_2,a_1-\beta_1,a_2-\beta_2).       \tag{10}
\]
若有负数，该分量为零。当 \(\boldsymbol\beta=(h,0,0)\) 时才有 \(\mathbf a'=\mathbf a\)。其他非零项全部落在 \(a'_0>a_0\) 的块上。单洞时就是 \(\mathbf a+\mathbf e_0-\mathbf e_1\) 或 \(\mathbf a+\mathbf e_0-\mathbf e_2\)。这一步只用到乘上的 Jastrow 因子完全是全纯的，故不改变颜色。

### 4.2　对角块张满

取外侧一般互异的坐标，按式 (9) 选择一张有序颜色表。这是外侧试探空间的线性泛函。固定内侧一张对应的标准颜色表，其余内侧排列由交替性确定，排序符号只依赖人数和排序。令 \(X_r,Y_r\) 为两侧的同色坐标，写
\[
 f_r(t)=\prod_{x\in X_r}(t-x),\qquad R=f_0f_1f_2,\qquad A_r=R^2 f_r .
\]
按式 (7)，对角块等于允许任意 \(h\) 个色 0 洞的块。提出内侧的 \(\Delta_k^2\prod_r\Delta(X_r)\) 和外侧的非零常数后，所有对角块读数正好由
\[
                P(X_0\sqcup Y_0)\prod_r\prod_{y\in Y_r}A_r(y)         \tag{11}
\]
给出，其中 \(P\) 为每变量次数至多 \(h\) 的对称多项式。这来自色 0 行列式除去满 Vandermonde，另两色已满占据。

单空穴时 \(P=e_l\)，空出的色 0 轨道编号为 \(i=m-1-l\)。对每组外侧点，
\[
 e_l(X_0\sqcup Y_0)=\sum_{b=0}^l e_b(X_0)e_{l-b}(Y_0)
\]
是对角为 1 的三角变换。对 \(h\) 个洞，可乘至多 \(h\) 个这样的因子后再作线性组合，因而能单独补进内侧任意每元上限 \(h\) 的对称式。这种操作可以针对每个外侧点分别进行。它改变式 (10) 的其他分量，但无法把这些分量移到同一档。

由[带电支撑证明第 4.3 节](charged_locality.md)的跨组张成式，式 (11) 的跨组乘积已张满三色分别对称、每元上限 \(2j+d_r\) 的所有乘积的线性张成。其需要 \(d_r-k\ge k-a_r\)，由 \(m\ge2k+h\) 保证。该引理在二元式幂上使用了 [Raicu、Sam、Weyman、Yang 定理 1.4](https://arxiv.org/pdf/2602.15175#page=2)。补进色 0 的 \(h\) 次并乘回各色 Vandermonde 后，三色全纯上限都恰为 \(2j+m-1=q\)。故这些实际切片在 \(\mathcal T_{\mathbf a}\) 上的**分量**张满整个块。

### 4.3　从分量到实际切片

从 \(a_0=k\) 向下归纳。当 \(a_0=k\) 时一切非对角项按式 (10) 为零，故整个块包含于 \(\mathcal R\)。若所有首色人数大于 \(a_0\) 的块都在 \(\mathcal R\)，任给 \(v\in\mathcal T_{\mathbf a}\)，第 4.2 节给出一个实际切片的线性组合
\[
                   v+w\in\mathcal R,\qquad
                   w\in\bigoplus_{a'_0>a_0}\mathcal T_{\mathbf a'} .
\]
由归纳假设 \(w\in\mathcal R\)，相减得到 \(v\in\mathcal R\)。同一 \(a_0\) 下不同的 \(a_1,a_2\) 之间并无干扰。结论为
\[
                           \mathcal R=\mathcal T_{\rm in}.             \tag{12}
\]
所以这里没有假定外侧泛函能在一个物理最高层洞中直接只保留色 0。实际消元允许把不同输入、不同外侧泛函所得的向量相加，恰好是支撑所允许的运算。

## 5　回到物理电子，得到多洞定理

投影前已经证明式 (12)。对上述任一外侧泛函 \(\lambda\)，利用第 2 节的外侧投影单射，在电子像上定义 \(\widetilde\lambda(P_{\rm out}v)=\lambda(v)\)，再向全部外侧电子空间延拓。于是
\[
 (1\otimes\widetilde\lambda)(P_{\rm in}\otimes P_{\rm out})\Phi
            =P_{\rm in}(1\otimes\lambda)\Phi
\]
对每个所用输入 \(\Phi\) 成立。电子投影按列分解。单射只要求在 \(\mathcal T_{\rm out}\) 上成立。内侧应用的是线性映射对一个已经成立的张成等式取像，任意内侧核都不影响这一步。

**定理 23。** 对式 (3) 的每个尺寸及每个 \(1\le s\le k\)，
\[
 \boxed{\quad R_s(C_{{\rm top},m,h})=R_s(C_{m,h})=
      R_s(\mathcal J_{m,h})=C_s(F)=W_s(F).\quad}                       \tag{13}
\]
证明是把式 (12) 的电子投影像 \(C_k(F)\) 与第 2 节的上界比较，再对所有较小的 \(s\) 重复同一论证。单空穴时[分工 01 全核定理](../hole/Jain37_qh1.md)给 \(\mathcal J_{m,1}=Z_{m,1}\) 及表中精确计数，定理 22 的式 (1) 得证。固定 \(h=2,3\) 时，对充分大 \(m\) 由[分工 02 的全核定理](../holes/answer23.md)同样可在式 (13) 中加入 \(R_s(Z_{m,h})\)。固定 \(h\ge4\) 的额外全核条件见[带电支撑证明第 9 节](charged_locality.md)。

实际上证明仅要求所取的洞子空间到 \(\bigwedge^h E_0^*\) 的坐标限制为满射。整个最高层洞空间是满足该假设的一个物理选择。

## 6　零能局域性及它的量词

取任意 \(1\le s\le k\) 及局部矩阵 \(v_s\ge0\) 作用在 \(\bigwedge^s V_F\) 上。将它作用于一组带标号的粒子并压缩到全反对称空间，或对全部 \(s\) 人子集求和。后一种期望比前一种多因子 \(\binom Ns\)。在任意子空间 \(X\) 上，
\[
 \operatorname{Tr}(v_s\rho_s(X))
  =\|\sqrt{v_s}\sqrt{\rho_s(X)}\|_{\rm HS}^2,\qquad
 \operatorname{Tr}(v_s\rho_s(X))=0\iff v_sR_s(X)=0.                     \tag{14}
\]
将 \(X\) 的正交基向量写成两侧系数矩阵 \(M_\nu\)，约化矩阵就是 \(\sum_\nu M_\nu M_\nu^\dagger/\dim X\)，这也验证了切片的支撑解释。正项之和若在 \(X\) 上为零，各项必分别满足式 (14)。式 (13) 保证从 \(X=C_{{\rm top},m,h}\) 换成 \(\mathcal J_{m,h}\) 后仍逐项为零。每个尺寸可任取不同的有限项数、体数及矩阵。

在式 (3) 下，[带电支撑证明第 5.1 节](charged_locality.md)的单射判据也适用于 \(b=m,\ H=h\) 的全体输入，所以
\[
          \dim C_{{\rm top},m,h}=\binom{m+2}h,\qquad
          \dim C_{m,h}=\binom{3m}h .                                  \tag{15}
\]
这两个数严格不等。令 \(K=\lfloor(m-2h-6)/12\rfloor\)。对 \(m\ge2h+18\)，
\[
  1+\left\lfloor\frac{N-5h-18}{36}\right\rfloor=K+1
     \le p_{\rm ff}(C_{{\rm top},m,h})\le N .                           \tag{16}
\]
下界只需式 (12) 的投影张满内侧 \(C_s(F)\)，以及普通输入切片包含于 \(C_s(F)\)。后者由第 2 节两侧分解直接得到。因此，**仅为得到式 (16)，甚至不需线性磁通引理或十体核的计数证书**。上界用全扇区的 \(1-P_{C_{{\rm top},m,h}}\)。代入 \(h=1\) 得式 (2)。

固定 \(h\ge1\) 时，[带电支撑证明第 8 节](charged_locality.md)所用的所有下界也随之保留。若 \(\mathsf H\) 满足上述条件并消去最高层洞，记 \(B=Z_{m,h}\cap\ker\mathsf H\)，则
\[
 \lim_{m\to\infty}\frac{\dim B}{\dim C_{{\rm top},m,h}}=4^h,\qquad
 \lim_{m\to\infty}
    \frac{\dim(B/C_{{\rm top},m,h})}{\dim Z_{m,h}}=1-4^{-h}.           \tag{17}
\]
这里关于 \(Z\) 的渐近计数使用[分工 02 的比例定理](../holes/ratio.md)。仅由式 (15)，已经有第一个比值的下极限至少 \(3^h\)。再用 [02 的多点插入](../holes/insertion.md)和[行像归属](../holes/counts.md)，下极限就至少为 \(4^h\)，无需计数上界。

## 7　相同支撑能否用二体观测区分

本节取单空穴 \(m\ge32\)，以便二人支撑等式适用。记电子单人自旋 \(\ell=F/2\)，\(\mathbf L=\sum_i\boldsymbol\ell_i\)，\(J_{ij}^2=(\boldsymbol\ell_i+\boldsymbol\ell_j)^2\)。有恒等式
\[
       \sum_{i<j}J_{ij}^2=N(N-2)\ell(\ell+1)+\mathbf L^2 .            \tag{18}
\]
由旋转不变性，\(\rho_1(C_{\rm top}),\rho_1(C),\rho_1(Z)\) 都是 \(1/(F+1)\) 倍的恒等矩阵。二人时有
\[
 \operatorname{Tr}\!\left(J_{12}^2\rho_2(X)\right)=
    \frac{N(N-2)\ell(\ell+1)+
          \operatorname{Tr}(P_X\mathbf L^2)/\dim X}{\binom N2}.        \tag{19}
\]
表中 \(C_{\rm top}\) 的 \(L\) 严格大于所有其他分支，\(Z/C\) 又只添入最低的那种自旋。因此式 (19) 在 \(C_{\rm top},C,Z\) 上依次严格下降。具体地，左边的两次相邻差分别为
\[
  \frac{m-1}{\binom N2},\qquad
  \frac{(m-2)(m+1)}{(4m-2)\binom N2}.
\]
三种二人密度矩阵两两不同，所有 \(s\ge2\) 的密度矩阵也因进一步取迹而两两不同。式 (1) 只断言零方向相同。

### 7.1　允许非零基态能量时的直接反例

令 \(L_t=(m+1)/2\)，取最大费米二人自旋 \(J_{\max}=2\ell-1\)。下列二体局部矩阵正半定，
\[
           q_{ij}=J_{\max}(J_{\max}+1)-J_{ij}^2 \ge0 .
\]
考虑
\[
        \mathsf H_\epsilon=B_{10,95}+\epsilon\sum_{i<j}q_{ij},
                \qquad \epsilon>0 .                                   \tag{20}
\]
由式 (18)，第二项之和是常数减去 \(\epsilon\mathbf L^2\)，与旋转不变的十体模型对易。在 \(Z\) 内，唯一最低分支即为 \(C_{\rm top}\)。固定有限尺寸，若十体模型在 \(Z^\perp\) 的最小本征值为 \(\delta_m>0\)，取
\[
       0<\epsilon<
       \frac{\delta_m}{1+(N\ell)(N\ell+1)-L_t(L_t+1)}
\]
即保证 \(Z^\perp\) 也没有更低或并列的态。若补空间为零，只需 \(\epsilon>0\)。故式 (20) 的基态空间恰为 \(C_{\rm top}\)。这一结论允许 \(\epsilon\) 随尺寸变化，未使用热力学能隙假设。基态的二体正项总能量严格大于零，因为 \(W_2(F)\) 含有 \(J<J_{\max}\) 的二人向量，式 (1)、(14) 排除二体正项总能量为零。事实上 \(D_2\) 含 \(\Delta_2\)，乘对称式后包含全部交替多项式。

### 7.2　只要求全局正半定时也有定长构造

若只要求每个 \(N\) 人算符在整个扇区上正半定，可直接取
\[
 \mathsf H'=B_{10,95}+
          \left(\mathbf L^2-L_t(L_t+1)\right)^2.                       \tag{21}
\]
平方展开中每个单项至多触及四个人，所以整个算符的最高体数至多 10。两个全局算符均为正半定，均消去 \(C_{\rm top}\)，其共同核恰为 \(C_{\rm top}\)。这里平方的展开包含不同项之间的抵消。具体地，\(m\ge56\) 时平方项本身无法重写为至多四体的局部正矩阵之和，\(m\ge128\) 时整个式 (21) 也无法重写为至多十体的局部正矩阵之和。两个结论各自使用相应体数的式 (1)。式 (20) 减去基态能量也给出这种区别。体数下界的正性必须施加于嵌入前的局部电子矩阵。

上述例子说明某些低体扰动确能区分不同自旋，未声称每种扰动都能区分它们，也未给出把同自旋重数空间完全分辨开的构造。[定理 32](every_spin.md)另行处理两份同自旋的任意混合，得到它们的零方向结论。比较[静态 Schur 补的全部矩阵元](../schur/Jain37_Schur.md)又是更强的另一项要求。

## 8　整支多重态与一条纯态

取 \(m\ge44\) 使三人支撑等式适用。最高层的一个极端磁量子数态已经能说明为什么第 1 节要说整支。取 \(s=m+1\) 的洞，式 (6) 只剩 \(e_{0,m-1}^*\)。在保留三人时，记 \(q=F-2(3-1)+2=F-2\)。由颜色 0 的全局最高轨道已经空出，乘上跨组因子以后，每个色 0 内侧全纯列的幂次至多 \(q-1\)。其他两色的幂次仍至多 \(q\)。在[线性磁通引理式 (3)](linear_cap.md)的位移 \(d=i-r\) 记法中，每行均有 \(d\le q-1\)。要得到极端构型
\[
                     (F-2,F-1,F)
\]
的总次数 \(3F-3\)，必须三行位移全为 \(q-1\)，因为 \(\Delta_3^2\) 给 6 次。但该档只有 \(r=0,1\) 两条行，三行交替化恒为零。这对每个外侧切片成立，也在外侧投影后成立。

另一方面，\(\det[1,\partial,\partial^2]\Delta_3^2\) 表示三行作用于三列并交替化，所得为非零常数乘 \(\Delta_3\)。对构型 \(0,1,2\) 的系数绝对值为 132。旋转交换两极，得到上述极端构型就在 \(W_3(F)\) 中。于是只保留这一个纯态时，三人支撑严格更小。对 \(k\ge3\) 若两边的 \(k\) 人支撑相同，再收缩到三人也应相同，所以同样存在差别。作为对照，[纯态判据](central_hole.md)证明中间一大段磁轨道对应的单个纯态均能张满。


