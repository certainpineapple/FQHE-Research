# F04 · 粒子切割支撑核对 · Particle support checks

[第三篇 F04](../../papers/03-schur.md#particlesupport) · [Paper III, F04](../../papers/03-schur.en.md#particlesupport) · [核验与复算 · Verification](../../VERIFICATION.md#holes)

在仓库根目录运行，保留断言。以下结果使用 Python 3.12.10、NumPy 1.26.4 和 SymPy 1.14.0。

Run from the repository root with assertions enabled. The reference run used Python 3.12.10, NumPy 1.26.4 and SymPy 1.14.0.

```sh
python -B checks/support/particle.py
python -B checks/support/regularize.py
```

## 粒子切割 · Particle cuts

[particle.py](particle.py) 取 s = (p+1)k。固定切割后保留的 k 个粒子，先用连续整数坐标检验式 (P.9) 行列式的最低非零颜色分量和 (P.10) 的差积。两色指投影前的两个旋量分量。若其中 a 个为第一色，b = k−a 个为第二色，在式 (P.13) 中用外侧两组根多项式的系数代替外侧位置。一般位置的根互异，首项系数可吸入整体系数。此类输入稠密，故全体系数的张成不变。

式 (P.13) 的输入多项式同时作变量缩放后再插值，可单独取出每个总次数。脚本按两色各自的非降指数列分块，以固定种子选整数系数，在模 1,000,003 的矩阵上找满秩子式。非零子式给出复数域上的下界，式 (P.17) 给出上界。两者在表中一致。保留侧还独立按式 (P.4) 投影。二体由差积的 p−1 次幂给出上界。末行的三体波函数在全对角消失，全对角限制的秩为 3N<sub>φ</sub>+1。

[particle.py](particle.py) sets s = (p+1)k and tests the first nonzero color sector of (P.9) against the Vandermonde product (P.10) at consecutive integer coordinates. The two colors label spinor components before projection. With a and b = k−a retained coordinates of each color, it samples the two exterior root polynomials in (P.13) through their coefficients. Polynomials with simple roots are dense and their leading coefficients only rescale a slice.

Scaling the arguments of all input polynomials together and interpolating isolates each total degree. The script indexes symmetric products by sorted exponent lists for each color and tests reproducible integer samples modulo 1,000,003. Nonzero minors certify lower bounds over the complex numbers. These meet the upper bounds from (P.17). The last column applies (P.4) independently on the retained side. The pair bound uses the (p−1)st power of the coordinate difference. In the last row vanishing on the triple diagonal removes 3N<sub>φ</sub>+1 independent directions.

| p | h | k | N | N<sub>φ</sub> | 投影前 · Before projection | 保留侧投影后 · Retained image |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 2 | 12 | 15 | 496 | 136 |
| 1 | 1 | 2 | 13 | 17 | 630 | 171 |
| 2 | 1 | 2 | 17 | 39 | 3003 | 780 |
| 2 | 2 | 2 | 18 | 42 | 3486 | 903 |
| 3 | 3 | 2 | 23 | 77 | 11476 | 2926 |
| 1 | 1 | 3 | 17 | 23 | 15180 | 2530 |

完整的支撑等式还依赖 (P.7) 中外侧投影的单射性。表中各行只核对构造中的分块和保留侧投影。

The full support equality also uses injectivity on the traced side in (P.7). The table tests the component blocks and retained-side projection.

## 可去极点 · Removable poles

[regularize.py](regularize.py) 另行检验[第二篇 (B.42)](../../papers/02-charged.md#twoholes) 的构造。它把可交换的平方零变量编码为位掩码。对 p = 1, 2, 3，取一个普通外点和一个特殊外点，检查一阶系数在相应极点处为零。再取 k 个保留粒子，其中 u 个特殊点。对下列每个 (k,u,p) 枚举全部特殊点子集，先清分母，再逐系数核对差商和次数上限。第三篇的通用证明见 (P.19)–(P.23)。

[regularize.py](regularize.py) separately tests the construction of [Paper II, (B.42)](../../papers/02-charged.en.md#twoholes). Bit masks encode commuting square-zero variables. At p = 1, 2, 3, the exterior test checks cancellation with one ordinary and one special exterior point. For k retained particles with u special points, the code tests every subset of the special points for each triple (k,u,p) below. It clears denominators and checks the divided differences coefficient by coefficient, including individual degree caps. The general argument is in (P.19)–(P.23).

```text
(1,1,1)  (2,1,2)  (2,2,1)  (2,2,2)  (2,2,3)
(3,2,1)  (3,2,2)  (3,3,1)  (3,3,2)
```
