# 任意固定空穴数维数的前三项与各构造的缺额

本篇用 poles.md 的两极公式，并给出第二种不依赖逐根计数的比例推导。设 \(K_h^{(1)},K_h^{(2)}\) 分别为 insertion.md 的四类单根、two_clusters.md 的单根加双根直接构造的维数，\(Z\) 仍为十体核。约定涉及负整数阶乘的项为零。

## 1　结果

令 \(X=4m-2\)。固定 \(h\ge2\)，在所有充分大 \(m\) 上
\[
 \boxed{\displaystyle
 \dim Z=
 \frac{X^h}{h!}-\frac{X^{h-1}}{(h-2)!}
  +\frac{X^{h-2}}{2(h-4)!}
  +\frac{29X^{h-2}}{6(h-3)!}+O_h(m^{h-3}) .}                      \tag{1}
\]
对 \(h=2\) 上式前三阶已经精确，对 \(h=3\) 再加常数 \(-41\) 即精确。这个常数对应以 \(X\) 为变量的展开。

构造与整个零模的差为
\[
 \begin{aligned}
 \dim Z-K_h^{(1)}(m)
    &=\frac{4^{h-1}}{(h-2)!}\,m^{h-1}+O_h(m^{h-2}),\quad h\ge2,\\
 \dim Z-K_h^{(2)}(m)
    &=\frac{18\cdot4^{h-3}}{(h-3)!}\,m^{h-2}+O_h(m^{h-3}),
               \quad h\ge3 .                                      \tag{2}
 \end{aligned}
\]
因此只计四种单根会漏掉次高阶，加入两种双根后仍会漏掉再低一阶。\(h\ge4\) 时，pure.md 和 separation.md 证明读数共同核本身是 \(\Theta_h(m^{h-4})\)，所以这些差的首项均在能被紧凑组读出的部分。

## 2　所有系数的生成式

沿用 poles.md，定义
\[
  G(y,x)=\sum_{a\ge0} y^a x^{w_a}H_a(x),\qquad
  P_r(x)=(1-x^r)[y^r]\log G(y,x),\quad r\ge1 .
\]
\(G\) 的零次项为一，\(w_a\ge0\) 对 \(a\ge1\) 成立。下述每个 \(P_r\) 都是有理系数多项式。设 \(g_r=P_r/(1-x^r)\)，在式 (1) 的两极公式中对空穴数作形式对数。取 \(z^{-2}=x\)，把第 \(r\) 次系数提出 \(z^{(m+1)r}\)，剩下
\[
                g_r(x)+x^{(m+1)r}g_r(1/x) .                       \tag{3}
\]
对 \(0,\ldots,r\) 共同选充分大 \(m\)，它是 Laurent 多项式。把 \(m+1\) 和 \(m\) 两式相减，便知 \((1-x^r)g_r(1/x)\) 是 Laurent 多项式。再用 \(g_r(x)\) 在零点正则，得到结论。故对固定 \(h\) 和充分大 \(m\)，可以只用 \(P_1,\ldots,P_h\) 写为
\[
 \operatorname{ch} Z^{\rm obs}_{m,h}(z)
   =[y^h]\exp\left(\sum_{r=1}^h
       y^r z^{(m+1)r}\frac{P_r(x)-x^{(m+2)r}P_r(1/x)}{1-x^r}\right).
                                                                    \tag{4}
\]
式内每个比式已是 Laurent 多项式。取 \(z=1\) 得
\[
 \boxed{\displaystyle
  \dim Z^{\rm obs}_{m,h}
    =[y^h]\exp\left(\sum_{r=1}^h y^r
              \left((m+2)P_r(1)-\frac{2}{r}P_r'(1)\right)\right).}   \tag{5}
\]
这是对固定 \(h\) 的精确多项式算法。另加 band.md 式 (8) 的配对部分即全维数。

由 stable.md、stable3.md 得
\[
 \begin{aligned}
 P_1(x)&=1+x+2x^2,\\
 P_2(x)&=-\tfrac12(1+x^2+2x^4)-x^2(1+x),\\
 P_3(x)&=\tfrac13(1+x^3+2x^6)
            +(1+x+x^2)(x^2+x^4-x^5+x^6+2x^7+2x^8).
 \end{aligned}
\]
故式 (5) 的指数前三项是
\[
                  Xy-Xy^2+\left(\tfrac{29}6 X-41\right)y^3.
\]
每个更高项关于 \(m\) 仅为一次，乘开后相对 \(m^h\) 至少少三次。式 (1) 随即得到，首项也再次给出相对普通三色的比值 \((4/3)^h\)。

## 3　由双空穴与三空穴的差推出式 (2)

要点是两种显式构造的总维数也有相同的“取对数后关于 \(m\) 一次”性质。以下给一个直接证明。给每种插入 \(i\) 赋大小 \(k_i\) 和计数 \(n_i\)。单根、双根分别为 \(k_i=1,2\)。由 two_clusters.md 式 (1)、(2)，这两种构造都可写成
\[
  K_h^{(j)}(m)=
     \sum_{\sum_i k_i n_i=h}
       \prod_i\binom{k_i m+\delta_i+\sum_l B_{il}n_l}{n_i},
\]
其中 \(\delta_i,B_{il}\) 与 \(m\) 无关。将顶上的仿射式看作广义二项式，取每个固定系数时 \(m\) 大即可。令
\[
   f(z)=\prod_i(1+z_i)^{k_i m+\delta_i},\qquad
   \phi_l(z)=\prod_i(1+z_i)^{B_{il}},\qquad
                    u_l=z_l/\phi_l(z).
\]
最后的坐标变换在原点切线恒等，存在形式逆 \(z=z(u)\)。将
\[
         [z^n] f(z)\prod_l \phi_l(z)^{n_l}
\]
写成带 \(\prod_i dz_i/z_i\) 的常数项。按 \(u\) 换元，等于
\[
         [u^n] f(z(u))
            \det\left(\frac{\partial\log z_i}{\partial\log u_j}\right).
\]
常数项换元可在每个 Laurent 单项式上验证。任何非零指数向量的单项微分形式都是一个恰当微分，留数为零，常数那一项的对数 Jacobian 的常数项为一。于是令 \(u_l=y^{k_l}\) 后，\(\sum_h y^h K_h^{(j)}\) 的对数关于 \(m\) 是仿射的，因 Jacobian 不含 \(m\)。

两种构造及式 (5) 的一次项相同，均为 \(X\)。四类单根与全体读数在 \(h=2\) 的差是 \(4m-12\)。加上双根后，首个差在 \(h=3\)，为 \(18m-66\)。第一处出现的差也正是对数在该阶的差。因此分别乘上余下单根的最高幂 \(X^{h-2}/(h-2)!\) 和 \(X^{h-3}/(h-3)!\)，更高对数项及多次使用差项都至少再低一次。于是式 (2) 得证。

## 4　符号核查

check_char.py 用独立变量 \(x,Y\) 表示 \(x=z^{-2},Y=x^m\)，把 answer23.md 的张量积公式和 poles.md 的两极公式作有理函数恒等式比较，适用于 \(h=2,3\) 的所有符号参数。spin.py 另用有界分拆计数计算各 \(L\) 多重态，单次查询只涉及固定项数的整数运算。
